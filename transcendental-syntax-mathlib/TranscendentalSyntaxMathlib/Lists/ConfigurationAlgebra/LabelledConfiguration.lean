import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Algebra
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.PlacedLabelledConfiguration

/-!
# Labelled configurations and the labelled configuration algebra

Paper II (Algebra) at main 0e8f3800, Definition 2.2 (ALG-003) and Definition 2.7 (ALG-008): the
labelled configurations, lists of labelled expressions up to variants, with their product,
forgetting the labels and labelling by itself, the occurrences required by Definition 2.10
(ALG-011), and the labelled configuration algebra `Λ`. With
the part of Proposition 2.8 (ALG-009) on these: `Λ` is a commutative `k`-algebra, and
`Forget : Λ → Alg` and `ι : Alg → Λ` are algebra homomorphisms with `Forget ∘ ι` the identity.

* `LabelledExpression`: a *labelled expression* `e/e'`, a value `e` and a label `e'`, an
  expression up to renaming (`Label`), with the value an instance of the label, (W1). Renaming the
  value keeps (W1) (`LabelledExpression.rename`), and `LabelledExpression.self e` is `e/e`.
* `LabelledVariant`: two lists of labelled expressions are *variants* when one renaming of the
  values carries one onto the other up to order. A renaming of each label is already absorbed,
  each label being taken up to renaming on its own; and a list up to order is a family indexed by
  a finite set of positions up to a bijection of the positions (`ofFamily_eq_ofFamily_iff`).
  Variants of two lists whose values have no variable in common, the variants having the same
  property, concatenate to a variant (`LabelledVariant.append`).
* `LabelledConfiguration`: a *labelled configuration*, a list of labelled expressions up to
  variants. The product is the configuration of the juxtaposition of lists whose values have no
  variable in common (`mk_mul_mk_of_apart`), with unit the empty configuration, and the labelled
  configurations form a commutative monoid (`instCommMonoid`). The configuration of a family
  indexed by a finite type is `ofFamily`: two families give one configuration exactly when a
  bijection of the indices and a renaming of the values carry one onto the other
  (`ofFamily_eq_ofFamily_iff`), and two families side by side whose values have no variable in
  common give the product (`ofFamily_sum_elim`).
* `LabelledConfiguration.Kept`: the labelled configurations that the requirement projection
  `cp_{B,R}` of Definition 2.10 (ALG-011) keeps, those with no occurrence required on `B` relative
  to `R` (`LabelledExpression.RequiredOn`), a label that is a literal on `B` lying in `R`.
* `LabelledConfiguration.forget`: *forgetting the labels*, the configuration of the values; and
  `Configuration.labelSelf`: a configuration *labelled by itself*. Both are monoid homomorphisms
  (`LabelledConfiguration.forgetHom`, `Configuration.labelSelfHom`), and forgetting the labels of
  a configuration labelled by itself gives it back (`Configuration.forget_labelSelf`).
* `LabelledConfigurationAlgebra k Symbol`: the *labelled configuration algebra* `Λ`, with basis
  the labelled configurations, a commutative `k`-algebra; and `forgetLabelsAlg` and
  `labelSelfAlg`: the maps `Forget : Λ → Alg` and `ι : Alg → Λ` of Definition 2.7, algebra
  homomorphisms with `Forget ∘ ι` the identity (`forgetLabelsAlg_comp_labelSelfAlg`).

The classes of the labelled configurations on positions (`PlacedLabelledConfiguration`) under the
permutations of the positions are these labelled configurations, when there are infinitely many
positions (`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ForgetLabelledPositions.lean`).

The package declarations used are `Item.rename_rename`, `Item.rename_id`, `Item.rename_congr`,
`Item.rename_perm_symm`, `VarOf`, `varOf_append`, `List.Perm.varOf_iff`, `varOf_map_rename`,
`varSet`, `mem_varSet`, `Apart`, `Apart.symm`, `apart_nil`, `renameApart`, `apart_renameApart`,
`Configuration`, `Configuration.mk`, `Configuration.mk_eq_mk`, `Configuration.ind`,
`Configuration.exists_apart`, `Configuration.mulRep`, `Configuration.mk_mul_mk`,
`Configuration.mk_mul_mk_of_apart`, `Configuration.ofMultiset`, `Configuration.ofFamily` and
`Configuration.exists_equiv_of_map_univ_eq`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Configuration.lean`); `exists_perm_glue`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedConfiguration.lean`);
`ConfigurationAlgebra` (`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Algebra.lean`);
and `Label`, `Label.mk`, `Label.mk_eq_mk`, `Label.sym`, `Label.IsInstance`, `Label.isInstance_self`,
`Label.IsInstance.of_isInstance` and `Item.isInstance_rename`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedLabelledConfiguration.lean`). The
core declarations used are `Item`, `Item.rename` and `Item.vars`.
-/

namespace Contraction

open TranscendentalSyntax

universe u

variable {Symbol : Type u}

/-! ## Labelled expressions -/

/-- A *labelled expression* `e/e'` (Paper II at main 0e8f3800, Definition 2.2, ALG-003): a value
`e` and a label `e'`, an expression up to renaming, with the value an instance of the label,
(W1). -/
@[ext]
structure LabelledExpression (Symbol : Type u) where
  /-- The value. -/
  value : Item Symbol
  /-- The label, an expression up to renaming. -/
  label : Label Symbol
  /-- (W1): the value is an instance of the label. -/
  isInstance : Label.IsInstance value label

namespace LabelledExpression

/-- Rename the variables of the value; the label, taken up to renaming on its own, is kept. -/
def rename (σ : Equiv.Perm ℕ) (x : LabelledExpression Symbol) : LabelledExpression Symbol :=
  ⟨x.value.rename σ, x.label, x.isInstance.of_isInstance (Item.isInstance_rename σ x.value)⟩

@[simp] theorem rename_value (σ : Equiv.Perm ℕ) (x : LabelledExpression Symbol) :
    (x.rename σ).value = x.value.rename σ := rfl

@[simp] theorem rename_label (σ : Equiv.Perm ℕ) (x : LabelledExpression Symbol) :
    (x.rename σ).label = x.label := rfl

theorem rename_rename (σ τ : Equiv.Perm ℕ) (x : LabelledExpression Symbol) :
    (x.rename σ).rename τ = x.rename (τ * σ) :=
  LabelledExpression.ext (by simp only [rename_value, Item.rename_rename, Equiv.Perm.coe_mul]) rfl

theorem rename_one (x : LabelledExpression Symbol) : x.rename 1 = x :=
  LabelledExpression.ext (by simp only [rename_value, Equiv.Perm.coe_one, Item.rename_id]) rfl

theorem rename_rename_symm (σ : Equiv.Perm ℕ) (x : LabelledExpression Symbol) :
    (x.rename σ).rename σ.symm = x :=
  LabelledExpression.ext (Item.rename_perm_symm σ x.value) rfl

/-- The expression `e` labelled by itself, `e/e` (Definition 2.2). -/
def self (e : Item Symbol) : LabelledExpression Symbol :=
  ⟨e, Label.mk e, Label.isInstance_self e⟩

theorem self_rename (σ : Equiv.Perm ℕ) (e : Item Symbol) :
    (self e).rename σ = self (e.rename σ) :=
  LabelledExpression.ext rfl (Label.mk_eq_mk.2 ⟨σ, rfl⟩)

/-- A labelled expression is *required on `B` relative to `R`* when its label is a literal on `B`
that lies in `R` (Paper II at main 0e8f3800, Definition 2.10, ALG-011). -/
def RequiredOn (R : Set (Label Symbol)) (B : Set Symbol) (x : LabelledExpression Symbol) : Prop :=
  x.label ∈ R ∧ ∃ f ∈ B, x.label.sym = some f

end LabelledExpression

open LabelledExpression

/-! ## Lists of labelled expressions -/

/-- The values of a list of labelled expressions. -/
def valueList (L : List (LabelledExpression Symbol)) : List (Item Symbol) := L.map value

theorem valueList_append (L L' : List (LabelledExpression Symbol)) :
    valueList (L ++ L') = valueList L ++ valueList L' :=
  List.map_append

theorem valueList_map_rename (σ : Equiv.Perm ℕ) (L : List (LabelledExpression Symbol)) :
    valueList (L.map (rename σ)) = (valueList L).map (Item.rename σ) := by
  simp only [valueList, List.map_map]
  rfl

theorem valueList_map_self (L : List (Item Symbol)) : valueList (L.map self) = L := by
  induction L with
  | nil => rfl
  | cons e L ih => exact congrArg (e :: ·) ih

theorem map_rename_one (L : List (LabelledExpression Symbol)) : L.map (rename 1) = L := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, rename_one]

theorem map_rename_map_rename (σ τ : Equiv.Perm ℕ) (L : List (LabelledExpression Symbol)) :
    (L.map (rename σ)).map (rename τ) = L.map (rename (τ * σ)) := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, rename_rename]

theorem map_rename_map_rename_symm (σ : Equiv.Perm ℕ) (L : List (LabelledExpression Symbol)) :
    (L.map (rename σ)).map (rename σ.symm) = L := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, rename_rename_symm]

theorem map_self_map_rename (σ : Equiv.Perm ℕ) (L : List (Item Symbol)) :
    (L.map self).map (rename σ) = (L.map (Item.rename σ)).map self := by
  induction L with
  | nil => rfl
  | cons e L ih => simp only [List.map_cons, ih, self_rename]

/-! ## Variants -/

/-- Two lists of labelled expressions are *variants* (Paper II at main 0e8f3800, Definition 2.2,
ALG-003) when one renaming of the values carries one onto the other up to order. -/
def LabelledVariant (L L' : List (LabelledExpression Symbol)) : Prop :=
  ∃ σ : Equiv.Perm ℕ, (L.map (rename σ)).Perm L'

theorem LabelledVariant.refl (L : List (LabelledExpression Symbol)) : LabelledVariant L L :=
  ⟨1, by rw [map_rename_one]⟩

theorem LabelledVariant.symm {L L' : List (LabelledExpression Symbol)} (h : LabelledVariant L L') :
    LabelledVariant L' L := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.symm, ?_⟩
  have := hσ.map (rename σ.symm)
  rw [map_rename_map_rename_symm] at this
  exact this.symm

theorem LabelledVariant.trans {L L' L'' : List (LabelledExpression Symbol)}
    (h : LabelledVariant L L') (h' : LabelledVariant L' L'') : LabelledVariant L L'' := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := h'
  refine ⟨τ * σ, ?_⟩
  have := hσ.map (rename τ)
  rw [map_rename_map_rename] at this
  exact this.trans hτ

theorem LabelledVariant.of_perm {L L' : List (LabelledExpression Symbol)} (h : L.Perm L') :
    LabelledVariant L L' :=
  ⟨1, by rw [map_rename_one]; exact h⟩

theorem labelledVariant_map_rename (σ : Equiv.Perm ℕ) (L : List (LabelledExpression Symbol)) :
    LabelledVariant L (L.map (rename σ)) :=
  ⟨σ, List.Perm.refl _⟩

/-- **Gluing.** Variants of two lists whose values have no variable in common concatenate to a
variant, when the values of the variants have no variable in common either. -/
theorem LabelledVariant.append {A A' B B' : List (LabelledExpression Symbol)}
    (hA : LabelledVariant A A') (hB : LabelledVariant B B') (h : Apart (valueList A) (valueList B))
    (h' : Apart (valueList A') (valueList B')) : LabelledVariant (A ++ B) (A' ++ B') := by
  obtain ⟨σ, hσ⟩ := hA
  obtain ⟨τ, hτ⟩ := hB
  have hσ' : ((valueList A).map (Item.rename σ)).Perm (valueList A') := by
    rw [← valueList_map_rename]
    exact hσ.map _
  have hτ' : ((valueList B).map (Item.rename τ)).Perm (valueList B') := by
    rw [← valueList_map_rename]
    exact hτ.map _
  have hσV : ∀ x, VarOf x (valueList A) → VarOf (σ x) (valueList A') := fun x hx =>
    (List.Perm.varOf_iff hσ').1 (varOf_map_rename.2 ⟨x, hx, rfl⟩)
  have hτV : ∀ x, VarOf x (valueList B) → VarOf (τ x) (valueList B') := fun x hx =>
    (List.Perm.varOf_iff hτ').1 (varOf_map_rename.2 ⟨x, hx, rfl⟩)
  obtain ⟨ρ, hρA, hρB⟩ := exists_perm_glue (V := varSet (valueList A))
    (W := varSet (valueList B)) σ τ
    (Finset.disjoint_left.2 fun x hxA hxB => h x (mem_varSet.1 hxA) (mem_varSet.1 hxB))
    (fun x hx y hy hxy => h' _ (hσV x (mem_varSet.1 hx)) (hxy ▸ hτV y (mem_varSet.1 hy)))
  refine ⟨ρ, ?_⟩
  have hA' : A.map (rename ρ) = A.map (rename σ) :=
    List.map_congr_left fun x hx => LabelledExpression.ext (Item.rename_congr fun y hy =>
      hρA y (mem_varSet.2 ⟨x.value, List.mem_map_of_mem hx, hy⟩)) rfl
  have hB' : B.map (rename ρ) = B.map (rename τ) :=
    List.map_congr_left fun x hx => LabelledExpression.ext (Item.rename_congr fun y hy =>
      hρB y (mem_varSet.2 ⟨x.value, List.mem_map_of_mem hx, hy⟩)) rfl
  rw [List.map_append, hA', hB']
  exact hσ.append hτ

/-- The setoid of variants. -/
instance labelledVariantSetoid : Setoid (List (LabelledExpression Symbol)) where
  r := LabelledVariant
  iseqv := ⟨LabelledVariant.refl, LabelledVariant.symm, LabelledVariant.trans⟩

/-! ## Labelled configurations -/

variable (Symbol) in
/-- A *labelled configuration* (Paper II at main 0e8f3800, Definition 2.2, ALG-003): a list of
labelled expressions up to variants. -/
def LabelledConfiguration : Type u := Quotient (labelledVariantSetoid (Symbol := Symbol))

namespace LabelledConfiguration

/-- The labelled configuration of a list. -/
def mk (L : List (LabelledExpression Symbol)) : LabelledConfiguration Symbol := Quotient.mk _ L

theorem mk_eq_mk {L L' : List (LabelledExpression Symbol)} : mk L = mk L' ↔ LabelledVariant L L' :=
  Quotient.eq

@[elab_as_elim]
theorem ind {motive : LabelledConfiguration Symbol → Prop} (h : ∀ L, motive (mk L))
    (K : LabelledConfiguration Symbol) : motive K :=
  Quotient.ind h K

theorem mk_map_rename (σ : Equiv.Perm ℕ) (L : List (LabelledExpression Symbol)) :
    mk (L.map (rename σ)) = mk L :=
  (mk_eq_mk.2 (labelledVariant_map_rename σ L)).symm

theorem mk_perm {L L' : List (LabelledExpression Symbol)} (h : L.Perm L') : mk L = mk L' :=
  mk_eq_mk.2 (LabelledVariant.of_perm h)

/-- `L` renamed apart from `K`: no variable of its values is one of the values of `K`. -/
def renameApartFrom (K L : List (LabelledExpression Symbol)) : List (LabelledExpression Symbol) :=
  L.map (rename (renameApart (valueList K) (valueList L)))

theorem apart_renameApartFrom (K L : List (LabelledExpression Symbol)) :
    Apart (valueList K) (valueList (renameApartFrom K L)) := by
  rw [renameApartFrom, valueList_map_rename]
  exact apart_renameApart _ _

theorem labelledVariant_renameApartFrom (K L : List (LabelledExpression Symbol)) :
    LabelledVariant L (renameApartFrom K L) :=
  labelledVariant_map_rename _ L

/-- Every list has a variant whose values have no variable in common with those of a given list. -/
theorem exists_apart (L K : List (LabelledExpression Symbol)) :
    ∃ L', mk L' = mk L ∧ Apart (valueList K) (valueList L') :=
  ⟨renameApartFrom K L, mk_map_rename _ _, apart_renameApartFrom K L⟩

/-- The representative of the product on lists: concatenate after renaming apart. -/
def mulRep (L L' : List (LabelledExpression Symbol)) : List (LabelledExpression Symbol) :=
  L ++ renameApartFrom L L'

theorem labelledVariant_mulRep_of_apart {L L' : List (LabelledExpression Symbol)}
    (h : Apart (valueList L) (valueList L')) : LabelledVariant (mulRep L L') (L ++ L') :=
  LabelledVariant.append (LabelledVariant.refl L) (labelledVariant_renameApartFrom L L').symm
    (apart_renameApartFrom L L') h

/-- The product of two labelled configurations (Paper II at main 0e8f3800, Definition 2.2,
ALG-003): the configuration of the juxtaposition of lists whose values have no variable in
common. -/
instance : Mul (LabelledConfiguration Symbol) where
  mul := Quotient.map₂ mulRep fun L₁ L₂ h L₁' L₂' h' =>
    LabelledVariant.append h ((labelledVariant_renameApartFrom L₁ L₁').symm.trans
        (h'.trans (labelledVariant_renameApartFrom L₂ L₂')))
      (apart_renameApartFrom L₁ L₁') (apart_renameApartFrom L₂ L₂')

/-- The empty labelled configuration, the unit of the product. -/
instance : One (LabelledConfiguration Symbol) := ⟨mk []⟩

theorem one_def : (1 : LabelledConfiguration Symbol) = mk [] := rfl

theorem mk_mul_mk (L L' : List (LabelledExpression Symbol)) : mk L * mk L' = mk (mulRep L L') :=
  rfl

/-- The product of the labelled configurations of two lists whose values have no variable in
common is the labelled configuration of their concatenation. -/
theorem mk_mul_mk_of_apart {L L' : List (LabelledExpression Symbol)}
    (h : Apart (valueList L) (valueList L')) : mk L * mk L' = mk (L ++ L') :=
  mk_eq_mk.2 (labelledVariant_mulRep_of_apart h)

/-- **Labelled configurations form a commutative monoid** under the product, with unit the empty
configuration (Proposition 2.8, ALG-009, for `Λ`). -/
instance instCommMonoid : CommMonoid (LabelledConfiguration Symbol) where
  mul_assoc C D K := by
    induction C using ind with | h A => ?_
    induction D using ind with | h B => ?_
    induction K using ind with | h E => ?_
    obtain ⟨B', hB', hAB⟩ := exists_apart B A
    obtain ⟨E', hE', hABE⟩ := exists_apart E (A ++ B')
    rw [← hB', ← hE', mk_mul_mk_of_apart hAB, mk_mul_mk_of_apart hABE]
    rw [valueList_append] at hABE
    have hBE : Apart (valueList B') (valueList E') := fun x hx =>
      hABE x (varOf_append.2 (Or.inr hx))
    have hAE : Apart (valueList A) (valueList (B' ++ E')) := fun x hx hx' => by
      rw [valueList_append] at hx'
      rcases varOf_append.1 hx' with hx' | hx'
      · exact hAB x hx hx'
      · exact hABE x (varOf_append.2 (Or.inl hx)) hx'
    rw [mk_mul_mk_of_apart hBE, mk_mul_mk_of_apart hAE, List.append_assoc]
  one_mul C := by
    induction C using ind with | h L => ?_
    rw [one_def, mk_mul_mk_of_apart (L := []) (apart_nil (valueList L)), List.nil_append]
  mul_one C := by
    induction C using ind with | h L => ?_
    rw [one_def, mk_mul_mk_of_apart (L' := []) (apart_nil (valueList L)).symm, List.append_nil]
  mul_comm C D := by
    induction C using ind with | h A => ?_
    induction D using ind with | h B => ?_
    obtain ⟨B', hB', hAB⟩ := exists_apart B A
    rw [← hB', mk_mul_mk_of_apart hAB, mk_mul_mk_of_apart hAB.symm]
    exact mk_perm List.perm_append_comm

/-! ### Multisets and indexed families -/

/-- The labelled configuration of a multiset of labelled expressions. -/
def ofMultiset (m : Multiset (LabelledExpression Symbol)) : LabelledConfiguration Symbol :=
  Quotient.liftOn m mk fun _ _ h => mk_perm h

@[simp] theorem ofMultiset_coe (L : List (LabelledExpression Symbol)) :
    ofMultiset (L : Multiset _) = mk L :=
  rfl

theorem ofMultiset_eq_ofMultiset_iff {m m' : Multiset (LabelledExpression Symbol)} :
    ofMultiset m = ofMultiset m' ↔ ∃ σ : Equiv.Perm ℕ, m.map (rename σ) = m' := by
  refine Quotient.inductionOn₂ m m' fun L L' => ?_
  change mk L = mk L' ↔ ∃ σ : Equiv.Perm ℕ,
    Multiset.map (rename σ) (L : Multiset (LabelledExpression Symbol)) =
      (L' : Multiset (LabelledExpression Symbol))
  rw [mk_eq_mk]
  simp only [Multiset.map_coe, Multiset.coe_eq_coe]
  rfl

theorem ofMultiset_map_rename (σ : Equiv.Perm ℕ) (m : Multiset (LabelledExpression Symbol)) :
    ofMultiset (m.map (rename σ)) = ofMultiset m :=
  (ofMultiset_eq_ofMultiset_iff.2 ⟨σ, rfl⟩).symm

/-- `x` is a variable of a value of a multiset of labelled expressions. -/
def MVarOf (x : ℕ) (m : Multiset (LabelledExpression Symbol)) : Prop := ∃ e ∈ m, x ∈ e.value.vars

theorem ofMultiset_add_of_apart {m m' : Multiset (LabelledExpression Symbol)}
    (h : ∀ x, MVarOf x m → ¬ MVarOf x m') :
    ofMultiset (m + m') = ofMultiset m * ofMultiset m' := by
  revert h
  refine Quotient.inductionOn₂ m m' fun L L' h => ?_
  change mk (L ++ L') = mk L * mk L'
  refine (mk_mul_mk_of_apart fun x hx hx' => h x ?_ ?_).symm
  · obtain ⟨e, he, hxe⟩ := hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    exact ⟨a, ha, hxe⟩
  · obtain ⟨e, he, hxe⟩ := hx'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    exact ⟨a, ha, hxe⟩

/-- The labelled configuration of labelled expressions indexed by a finite type: the positions are
the indices. -/
noncomputable def ofFamily {ι : Type*} [Fintype ι] (e : ι → LabelledExpression Symbol) :
    LabelledConfiguration Symbol :=
  ofMultiset (Finset.univ.val.map e)

theorem ofFamily_fin (L : List (LabelledExpression Symbol)) : ofFamily L.get = mk L := by
  rw [ofFamily, Fin.univ_val_map, List.ofFn_get]
  rfl

/-- Reindexing a family does not change its labelled configuration. -/
theorem ofFamily_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (β : ι ≃ κ)
    (e : κ → LabelledExpression Symbol) : ofFamily (e ∘ β) = ofFamily e := by
  rw [ofFamily, ofFamily, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Renaming the values of a family does not change its labelled configuration. -/
theorem ofFamily_rename {ι : Type*} [Fintype ι] (σ : Equiv.Perm ℕ)
    (e : ι → LabelledExpression Symbol) : ofFamily (fun i => (e i).rename σ) = ofFamily e := by
  rw [ofFamily, ofFamily, ← ofMultiset_map_rename σ (Finset.univ.val.map e), Multiset.map_map]
  rfl

/-- **Families of one labelled configuration.** Two finite families give the same labelled
configuration exactly when a bijection of their positions and a renaming of the values carry one
onto the other. -/
theorem ofFamily_eq_ofFamily_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {e : ι → LabelledExpression Symbol} {e' : κ → LabelledExpression Symbol} :
    ofFamily e = ofFamily e' ↔
      ∃ (β : ι ≃ κ) (σ : Equiv.Perm ℕ), ∀ i, e' (β i) = (e i).rename σ := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := ofMultiset_eq_ofMultiset_iff.1 h
    rw [Multiset.map_map] at hσ
    obtain ⟨β, hβ⟩ := Configuration.exists_equiv_of_map_univ_eq hσ
    exact ⟨β, σ, hβ⟩
  · rintro ⟨β, σ, h⟩
    rw [← ofFamily_rename σ e, ← ofFamily_comp_equiv β e']
    congr 1
    funext i
    exact (h i).symm

/-- Every labelled configuration is the labelled configuration of a family indexed by `Fin n`. -/
theorem exists_ofFamily (K : LabelledConfiguration Symbol) :
    ∃ (n : ℕ) (e : Fin n → LabelledExpression Symbol), ofFamily e = K := by
  induction K using ind with | h L => exact ⟨L.length, fun i => L[i], ofFamily_fin L⟩

/-- `x` is a variable of a value of a family of labelled expressions. -/
def FVarOf {ι : Type*} (x : ℕ) (e : ι → LabelledExpression Symbol) : Prop :=
  ∃ i, x ∈ (e i).value.vars

/-- The labelled configuration of two families whose values have no variable in common, side by
side, is the product of their labelled configurations. -/
theorem ofFamily_sum_elim {ι κ : Type*} [Fintype ι] [Fintype κ]
    {e : ι → LabelledExpression Symbol} {e' : κ → LabelledExpression Symbol}
    (h : ∀ x, FVarOf x e → ¬ FVarOf x e') :
    ofFamily (Sum.elim e e') = ofFamily e * ofFamily e' := by
  rw [ofFamily, ofFamily, ofFamily, ← ofMultiset_add_of_apart]
  · congr 1
    rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.map_disjSum]
    rfl
  · rintro x ⟨a, ha, hx⟩ ⟨b, hb, hx'⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hb
    exact h x ⟨i, hx⟩ ⟨k, hx'⟩

/-! ### Forgetting the labels -/

/-- **Forgetting the labels** (Paper II at main 0e8f3800, Definition 2.2, ALG-003): the
configuration of the values. -/
def forget (K : LabelledConfiguration Symbol) : Configuration Symbol :=
  Quotient.liftOn K (fun L => Configuration.mk (valueList L)) fun L L' h => by
    obtain ⟨σ, hσ⟩ := h
    refine Configuration.mk_eq_mk.2 ⟨σ, ?_⟩
    rw [← valueList_map_rename]
    exact hσ.map _

theorem forget_mk (L : List (LabelledExpression Symbol)) :
    (mk L).forget = Configuration.mk (valueList L) :=
  rfl

theorem forget_one : (1 : LabelledConfiguration Symbol).forget = 1 := rfl

theorem forget_mul (K K' : LabelledConfiguration Symbol) :
    (K * K').forget = K.forget * K'.forget := by
  induction K using ind with | h L => ?_
  induction K' using ind with | h L' => ?_
  rw [mk_mul_mk, forget_mk, forget_mk, forget_mk, Configuration.mk_mul_mk, mulRep,
    Configuration.mulRep, valueList_append, renameApartFrom, valueList_map_rename]

theorem forget_ofMultiset (m : Multiset (LabelledExpression Symbol)) :
    (ofMultiset m).forget = Configuration.ofMultiset (m.map value) :=
  Quotient.inductionOn m fun _ => rfl

/-- The labels of a family forgotten: the configuration of its values. -/
theorem forget_ofFamily {ι : Type*} [Fintype ι] (e : ι → LabelledExpression Symbol) :
    (ofFamily e).forget = Configuration.ofFamily fun i => (e i).value := by
  rw [ofFamily, forget_ofMultiset, Multiset.map_map]
  rfl

variable (Symbol) in
/-- Forgetting the labels, a monoid homomorphism. -/
def forgetHom : LabelledConfiguration Symbol →* Configuration Symbol where
  toFun := forget
  map_one' := forget_one
  map_mul' := forget_mul

@[simp] theorem forgetHom_apply (K : LabelledConfiguration Symbol) :
    forgetHom Symbol K = K.forget :=
  rfl

/-! ### Required occurrences -/

/-- The requirement projection `cp_{B,R}` keeps `K` when no occurrence of `K` is required on `B`
relative to `R` (Paper II at main 0e8f3800, Definition 2.10, ALG-011). A renaming of the values
keeps the labels, so this does not depend on the list. -/
def Kept (R : Set (Label Symbol)) (B : Set Symbol) (K : LabelledConfiguration Symbol) : Prop :=
  Quotient.liftOn K (fun L => ∀ x ∈ L, ¬ x.RequiredOn R B) fun L L' h => by
    obtain ⟨σ, hσ⟩ := h
    refine propext ⟨fun hL x hx => ?_, fun hL' y hy =>
      hL' (y.rename σ) (hσ.subset (List.mem_map_of_mem (f := rename σ) hy))⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hσ.symm.subset hx)
    exact hL y hy

theorem kept_ofMultiset {R : Set (Label Symbol)} {B : Set Symbol}
    (m : Multiset (LabelledExpression Symbol)) :
    (ofMultiset m).Kept R B ↔ ∀ x ∈ m, ¬ x.RequiredOn R B :=
  Quotient.inductionOn m fun L => by
    change (∀ x ∈ L, ¬ x.RequiredOn R B) ↔
      ∀ x ∈ (L : Multiset (LabelledExpression Symbol)), ¬ x.RequiredOn R B
    simp only [Multiset.mem_coe]

/-- A family is kept exactly when none of its labelled expressions is required. -/
theorem kept_ofFamily {R : Set (Label Symbol)} {B : Set Symbol} {ι : Type*} [Fintype ι]
    (e : ι → LabelledExpression Symbol) :
    (ofFamily e).Kept R B ↔ ∀ i, ¬ (e i).RequiredOn R B := by
  rw [ofFamily, kept_ofMultiset]
  refine ⟨fun h i => h _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i)), fun h x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
  exact h i

end LabelledConfiguration

/-! ## Labelling by itself -/

namespace Configuration

/-- A configuration *labelled by itself* (Paper II at main 0e8f3800, Definition 2.2, ALG-003):
`[e_1, …, e_n]` labelled as `[e_1/e_1, …, e_n/e_n]`. -/
def labelSelf (C : Configuration Symbol) : LabelledConfiguration Symbol :=
  Quotient.liftOn C (fun L => LabelledConfiguration.mk (L.map self)) fun L L' h => by
    obtain ⟨σ, hσ⟩ := h
    refine LabelledConfiguration.mk_eq_mk.2 ⟨σ, ?_⟩
    rw [map_self_map_rename]
    exact hσ.map _

theorem labelSelf_mk (L : List (Item Symbol)) :
    (mk L).labelSelf = LabelledConfiguration.mk (L.map self) :=
  rfl

theorem labelSelf_one : (1 : Configuration Symbol).labelSelf = 1 := rfl

theorem labelSelf_mul (C C' : Configuration Symbol) :
    (C * C').labelSelf = C.labelSelf * C'.labelSelf := by
  induction C using Configuration.ind with | h L => ?_
  induction C' using Configuration.ind with | h L₀ => ?_
  obtain ⟨L', hL', hap⟩ := Configuration.exists_apart L₀ L
  rw [← hL', mk_mul_mk_of_apart hap, labelSelf_mk, labelSelf_mk, labelSelf_mk,
    LabelledConfiguration.mk_mul_mk_of_apart (by rwa [valueList_map_self, valueList_map_self]),
    List.map_append]

/-- Forgetting the labels of a configuration labelled by itself gives it back. -/
theorem forget_labelSelf (C : Configuration Symbol) : C.labelSelf.forget = C := by
  induction C using Configuration.ind with
  | h L => rw [labelSelf_mk, LabelledConfiguration.forget_mk, valueList_map_self]

variable (Symbol) in
/-- Labelling by itself, a monoid homomorphism. -/
def labelSelfHom : Configuration Symbol →* LabelledConfiguration Symbol where
  toFun := labelSelf
  map_one' := labelSelf_one
  map_mul' := labelSelf_mul

@[simp] theorem labelSelfHom_apply (C : Configuration Symbol) :
    labelSelfHom Symbol C = C.labelSelf :=
  rfl

end Configuration

/-! ## The labelled configuration algebra -/

/-- The *labelled configuration algebra* `Λ` (Paper II at main 0e8f3800, Definition 2.7, ALG-008):
the vector space over `k` with basis the labelled configurations, the product of labelled
configurations extended bilinearly, and unit the empty configuration; a commutative `k`-algebra
(Proposition 2.8, ALG-009). -/
abbrev LabelledConfigurationAlgebra (k : Type*) [Field k] (Symbol : Type u) :=
  MonoidAlgebra k (LabelledConfiguration Symbol)

/-- **`Forget : Λ → Alg`** (Paper II at main 0e8f3800, Definition 2.7, ALG-008): forgetting the
labels extended linearly, an algebra homomorphism (Proposition 2.8, ALG-009). -/
noncomputable def forgetLabelsAlg (k : Type*) [Field k] (Symbol : Type u) :
    LabelledConfigurationAlgebra k Symbol →ₐ[k] ConfigurationAlgebra k Symbol :=
  MonoidAlgebra.mapDomainAlgHom k k (LabelledConfiguration.forgetHom Symbol)

/-- **`ι : Alg → Λ`** (Paper II at main 0e8f3800, Definition 2.7, ALG-008): labelling by itself
extended linearly, an algebra homomorphism (Proposition 2.8, ALG-009). -/
noncomputable def labelSelfAlg (k : Type*) [Field k] (Symbol : Type u) :
    ConfigurationAlgebra k Symbol →ₐ[k] LabelledConfigurationAlgebra k Symbol :=
  MonoidAlgebra.mapDomainAlgHom k k (Configuration.labelSelfHom Symbol)

variable {k : Type*} [Field k]

theorem forgetLabelsAlg_single (K : LabelledConfiguration Symbol) (a : k) :
    forgetLabelsAlg k Symbol (MonoidAlgebra.single K a) = MonoidAlgebra.single K.forget a := by
  rw [forgetLabelsAlg, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
    LabelledConfiguration.forgetHom_apply]

theorem labelSelfAlg_single (C : Configuration Symbol) (a : k) :
    labelSelfAlg k Symbol (MonoidAlgebra.single C a) = MonoidAlgebra.single C.labelSelf a := by
  rw [labelSelfAlg, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
    Configuration.labelSelfHom_apply]

/-- **`Forget ∘ ι` is the identity** (Paper II at main 0e8f3800, Proposition 2.8, ALG-009). -/
theorem forgetLabelsAlg_comp_labelSelfAlg (k : Type*) [Field k] (Symbol : Type u) :
    (forgetLabelsAlg k Symbol).comp (labelSelfAlg k Symbol) =
      AlgHom.id k (ConfigurationAlgebra k Symbol) := by
  have h : (LabelledConfiguration.forgetHom Symbol).comp (Configuration.labelSelfHom Symbol) =
      MonoidHom.id (Configuration Symbol) :=
    MonoidHom.ext Configuration.forget_labelSelf
  rw [forgetLabelsAlg, labelSelfAlg, ← MonoidAlgebra.mapDomainAlgHom_comp, h,
    MonoidAlgebra.mapDomainAlgHom_id]

end Contraction
