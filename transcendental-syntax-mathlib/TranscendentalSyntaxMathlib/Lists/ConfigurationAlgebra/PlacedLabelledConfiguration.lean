import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.PlacedContraction

/-!
# Labelled configurations on positions

Paper II (Algebra) at main 0e8f3800, Proposition 3.17(1) (ALG-023): in stellar resolution as a
linear contraction system (Definition 3.1, ALG-013), "the types are the expressions up to renaming,
with complementarity of literals, the configurations on `S` are the labelled lists on `S` up to
variants fixing positions, and contraction is that of Definition 2.3". The labelled expressions
and configurations are those of Definition 2.2 (ALG-003). Positions are taken in one fixed type
`Pos`, as in `LinearContractionSystem`.

* `Item.IsInstance`: `e` is an *instance* of `e'` when a substitution carries `e'` to `e`, and
  `Item.Renaming`: `e` and `e'` are *renamings* of each other when a renaming of the variables
  carries one onto the other.
* `Label`: the expressions up to renaming, the labels of Definition 2.2, "each taken up to renaming
  on its own". Their sign and symbol (`Label.head`, `Label.sym`), and *complementarity*
  (`Label.Complementary`): complementary literals, in the sense of Paper I's Definition
  "Complementary literals" (`Literal.Complementary`). `Label.IsInstance e a`: the value `e` is an
  instance of the label `a`, condition (W1). Complementarity descends from instances
  (`Item.Complementary.of_isInstance`), Fact 2.4(1) (ALG-005).
* `PlacedLabelledConfiguration`: a labelled configuration on positions, given by the configuration
  of its values (`PlacedConfiguration`, the values up to one renaming) and a label at each
  position, the label `Label.off` off the positions, with every value an instance of its label
  (`PlacedConfiguration.LabelledBy`). These are the labelled lists on positions up to variants
  fixing positions: a list of labelled expressions on positions (`PlacedLabelledList`) gives one
  (`PlacedLabelledList.toConfiguration`), every labelled configuration comes from one
  (`PlacedLabelledList.exists_toConfiguration_eq`), and two give the same exactly when one
  renaming of the values and a renaming of each label carry one onto the other
  (`PlacedLabelledList.toConfiguration_eq_iff`). The labelled configurations without positions,
  the classes of these under the permutations of `Pos`, are `LabelledConfiguration`
  (`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledConfiguration.lean`).
* `PlacedList.labelSelf`: a list on positions *labelled by itself* (Definition 2.2), each value its
  own label, a labelled list on positions.
* The permutations of `Pos` act by moving the values and the labels; the product puts the values
  side by side after renaming apart and keeps the labels (`mul_values`, `mul_label`), with unit
  the configuration on no position. With `positions_smul`, `label_smul`, `smul_eq_self`,
  `positions_mul`, `label_mul_of_mem_left`, `label_mul_of_mem_right`, `smul_mul`,
  `mul_comm_of_disjoint`, `mul_assoc` and `one_mul`.
* `contract`: contraction along a set of pairs, Definition 2.3 (ALG-004). The values contract as in
  the list model (`PlacedConfiguration.contract`), with a principal unifier of the equations of the
  pairs applied to the values, and the labels are kept (`residual`). The laws of Definition 3.1:
  (C1) `label_of_contract_eq_some`, (C2) `contract_smul`, (C3) `contract_mul`, (C4)
  `contract_empty` and `contract_union`; and the positions of a contraction are those outside the
  pairs (`positions_of_contract_eq_some`).

As for the list model, the product is defined on all labelled configurations, the values and the
labels of the first factor winning on a shared position, and contraction along every set of pairs:
the laws hold without asking the labels of a pair to be complementary.

The package declarations used are `pairSupport`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); the lists on positions
and their configurations, `PlacedList` with the field `item`, `PlacedList.Variant`,
`PlacedList.transport`, `PlacedList.mem_transport_positions`, `PlacedList.glue`, and
`PlacedConfiguration` with `mk`, `mk_eq_mk`, `ind`, `exists_apart`, `positions`, `positions_mk`,
`positions_smul`, `smul_eq_self`, `mk_mul_mk_of_apart`, `positions_mul`, `smul_mul`,
`mul_comm_of_disjoint`, `mul_assoc` and `one_mul`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedConfiguration.lean`);
`PlacedConfiguration.contract`, `PlacedList.contractWith`, `PlacedList.eq_of_contractRep_eq_some`,
`positions_of_contract_eq_some`, `contract_smul`, `contract_mul`, `contract_empty` and
`contract_union`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedContraction.lean`); `Item.head`,
`Item.head_rename` and `Item.head_subst`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Matching.lean`); and
`Item.rename_rename`, `Item.rename_id` and `Item.rename_perm_symm`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Configuration.lean`). The core
declarations used are `Item`, `Item.literal`, `Item.term`, `Literal`, `Literal.subst`,
`Literal.Complementary`, `Literal.Complementary.symm`, `Literal.Complementary.of_subst`,
`Item.subst`, `Item.rename`, `Item.subst_comp`, `Item.subst_var`, `Term`, `Term.subst`, `Term.var`
and `Sign`.
-/

namespace Contraction

open TranscendentalSyntax

universe u v

variable {Symbol : Type u}

/-! ## Instances and renamings of expressions -/

namespace Item

/-- `e` is an *instance* of `e'`: some substitution carries `e'` to `e`. -/
def IsInstance (e e' : Item Symbol) : Prop := ∃ θ : ℕ → Term Symbol, e = e'.subst θ

theorem isInstance_refl (e : Item Symbol) : IsInstance e e :=
  ⟨Term.var, (TranscendentalSyntax.Item.subst_var e).symm⟩

theorem IsInstance.trans {e e' e'' : Item Symbol} (h : IsInstance e e') (h' : IsInstance e' e'') :
    IsInstance e e'' := by
  obtain ⟨θ, rfl⟩ := h
  obtain ⟨θ', rfl⟩ := h'
  exact ⟨fun x => (θ' x).subst θ, TranscendentalSyntax.Item.subst_comp θ' θ e''⟩

theorem isInstance_subst (θ : ℕ → Term Symbol) (e : Item Symbol) : IsInstance (e.subst θ) e :=
  ⟨θ, rfl⟩

theorem isInstance_rename (f : ℕ → ℕ) (e : Item Symbol) : IsInstance (e.rename f) e :=
  ⟨fun y => .var (f y), rfl⟩

/-- An instance has the sign and the symbol of the literal it is an instance of, and is a term
when that is one. -/
theorem IsInstance.head_eq {e e' : Item Symbol} (h : IsInstance e e') :
    Item.head e = Item.head e' := by
  obtain ⟨θ, rfl⟩ := h
  exact Item.head_subst θ e'

/-- `e` and `e'` are *renamings* of each other: a renaming of the variables carries `e` onto
`e'`. -/
def Renaming (e e' : Item Symbol) : Prop := ∃ σ : Equiv.Perm ℕ, e' = e.rename σ

theorem Renaming.refl (e : Item Symbol) : Renaming e e :=
  ⟨1, by rw [Equiv.Perm.coe_one, rename_id]⟩

theorem Renaming.symm {e e' : Item Symbol} (h : Renaming e e') : Renaming e' e := by
  obtain ⟨σ, rfl⟩ := h
  exact ⟨σ.symm, (rename_perm_symm σ e).symm⟩

theorem Renaming.trans {e e' e'' : Item Symbol} (h : Renaming e e') (h' : Renaming e' e'') :
    Renaming e e'' := by
  obtain ⟨σ, rfl⟩ := h
  obtain ⟨τ, rfl⟩ := h'
  exact ⟨τ * σ, by rw [rename_rename, Equiv.Perm.coe_mul]⟩

/-- A renaming of `e` is an instance of `e`. -/
theorem Renaming.isInstance {e e' : Item Symbol} (h : Renaming e e') : IsInstance e' e := by
  obtain ⟨σ, rfl⟩ := h
  exact isInstance_rename σ e

/-- The setoid of renamings. -/
instance renamingSetoid : Setoid (Item Symbol) where
  r := Renaming
  iseqv := ⟨Renaming.refl, Renaming.symm, Renaming.trans⟩

/-- Two items are *complementary literals* (Paper I, Definition "Complementary literals"):
literals with opposite signs, the same symbol, and arguments with a common instance once their
variables are renamed apart. -/
def Complementary (e e' : Item Symbol) : Prop :=
  ∃ a b : Literal Symbol, e = .literal a ∧ e' = .literal b ∧ Literal.Complementary a b

theorem Complementary.symm {e e' : Item Symbol} (h : Complementary e e') : Complementary e' e := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := h
  exact ⟨b, a, rfl, rfl, hab.symm⟩

/-- **Complementarity descends from instances** (Paper II at main 0e8f3800, Fact 2.4(1),
ALG-005; Paper I, Fact "Complementarity descends from instances"): if instances of two items are
complementary literals, so are the items. -/
theorem Complementary.of_isInstance {e₁ e₂ e₁' e₂' : Item Symbol} (h : Complementary e₁ e₂)
    (h₁ : IsInstance e₁ e₁') (h₂ : IsInstance e₂ e₂') : Complementary e₁' e₂' := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := h
  obtain ⟨σ, hσ⟩ := h₁
  obtain ⟨τ, hτ⟩ := h₂
  cases e₁' with
  | term t => exact absurd hσ (by simp [TranscendentalSyntax.Item.subst])
  | literal a' =>
    cases e₂' with
    | term u => exact absurd hτ (by simp [TranscendentalSyntax.Item.subst])
    | literal b' =>
      have ha : a = a'.subst σ := by
        simpa [TranscendentalSyntax.Item.subst] using hσ
      have hb : b = b'.subst τ := by
        simpa [TranscendentalSyntax.Item.subst] using hτ
      rw [ha, hb] at hab
      exact ⟨a', b', rfl, rfl, Literal.Complementary.of_subst hab⟩

end Item

/-! ## Labels -/

variable (Symbol) in
/-- **Labels** (Paper II at main 0e8f3800, Definition 2.2, ALG-003, and Proposition 3.17(1),
ALG-023): the expressions up to renaming. A label "has variables of its own and is taken up to
renaming on its own"; the labels are the types of stellar resolution as a linear contraction
system. -/
def Label : Type u := Quotient (Item.renamingSetoid (Symbol := Symbol))

namespace Label

/-- The label of an expression. -/
def mk (e : Item Symbol) : Label Symbol := Quotient.mk _ e

theorem mk_eq_mk {e e' : Item Symbol} : mk e = mk e' ↔ Item.Renaming e e' := Quotient.eq

@[elab_as_elim]
theorem ind {motive : Label Symbol → Prop} (h : ∀ e, motive (mk e)) (a : Label Symbol) :
    motive a :=
  Quotient.ind h a

/-- The label used off the positions of a configuration: that of a variable. -/
def off : Label Symbol := mk (.term (.var 0))

/-- The sign and the symbol of a literal label; nothing for a term. -/
def head (a : Label Symbol) : Option (Sign × Symbol) :=
  Quotient.liftOn a Item.head fun _ _ h => by
    obtain ⟨σ, rfl⟩ := h
    exact (Item.head_rename σ _).symm

@[simp] theorem head_mk (e : Item Symbol) : (mk e).head = Item.head e := rfl

/-- The symbol of a literal label; nothing for a term. -/
def sym (a : Label Symbol) : Option Symbol := a.head.map Prod.snd

theorem complementary_congr {e₁ e₂ e₁' e₂' : Item Symbol} (h₁ : Item.Renaming e₁ e₁')
    (h₂ : Item.Renaming e₂ e₂') : Item.Complementary e₁ e₂ ↔ Item.Complementary e₁' e₂' :=
  ⟨fun h => h.of_isInstance h₁.symm.isInstance h₂.symm.isInstance,
    fun h => h.of_isInstance h₁.isInstance h₂.isInstance⟩

/-- **Complementary labels** (Paper II at main 0e8f3800, Proposition 3.17(1), ALG-023):
complementary literals, "with complementarity of literals". -/
def Complementary (a b : Label Symbol) : Prop :=
  Quotient.liftOn₂ a b Item.Complementary fun _ _ _ _ h₁ h₂ => propext (complementary_congr h₁ h₂)

@[simp] theorem complementary_mk {e e' : Item Symbol} :
    Complementary (mk e) (mk e') ↔ Item.Complementary e e' :=
  Iff.rfl

theorem Complementary.symm {a b : Label Symbol} (h : Complementary a b) : Complementary b a := by
  induction a using ind with
  | h e =>
    induction b using ind with
    | h e' => exact Item.Complementary.symm h

/-- Complementary labels are literals. -/
theorem Complementary.isSome_sym {a b : Label Symbol} (h : Complementary a b) : a.sym.isSome := by
  induction a using ind with
  | h e =>
    induction b using ind with
    | h e' =>
      obtain ⟨c, d, rfl, rfl, -⟩ := h
      rfl

/-- Complementary labels have the same symbol. -/
theorem Complementary.sym_eq {a b : Label Symbol} (h : Complementary a b) : a.sym = b.sym := by
  induction a using ind with
  | h e =>
    induction b using ind with
    | h e' =>
      obtain ⟨c, d, rfl, rfl, hcd⟩ := h
      simp only [sym, head_mk, Item.head, Option.map_some, hcd.2.1]

theorem isInstance_congr {e e' e'' : Item Symbol} (h : Item.Renaming e' e'') :
    Item.IsInstance e e' ↔ Item.IsInstance e e'' :=
  ⟨fun h' => h'.trans h.symm.isInstance, fun h' => h'.trans h.isInstance⟩

/-- **(W1)** (Paper II at main 0e8f3800, Definition 2.2, ALG-003): the value `e` is an instance of
the label `a`. -/
def IsInstance (e : Item Symbol) (a : Label Symbol) : Prop :=
  Quotient.liftOn a (Item.IsInstance e) fun _ _ h => propext (isInstance_congr h)

@[simp] theorem isInstance_mk {e e' : Item Symbol} : IsInstance e (mk e') ↔ Item.IsInstance e e' :=
  Iff.rfl

/-- An expression is an instance of its own label. -/
theorem isInstance_self (e : Item Symbol) : IsInstance e (mk e) := Item.isInstance_refl e

theorem IsInstance.of_isInstance {e e' : Item Symbol} {a : Label Symbol} (h : Item.IsInstance e e')
    (h' : IsInstance e' a) : IsInstance e a := by
  induction a using ind with
  | h e'' => exact h.trans h'

/-- A value has the sign and the symbol of its label, and is a term when its label is one. -/
theorem IsInstance.head_eq {e : Item Symbol} {a : Label Symbol} (h : IsInstance e a) :
    Item.head e = a.head := by
  induction a using ind with
  | h e' => exact Item.IsInstance.head_eq h

end Label

/-! ## Values labelled at each position -/

namespace PlacedConfiguration

variable {Pos : Type v}

theorem labelledBy_congr {L L' : PlacedList Symbol Pos} (ℓ : Pos → Label Symbol)
    (h : L.Variant L') :
    (∀ p ∈ L.positions, Label.IsInstance (L.item p) (ℓ p)) ↔
      ∀ p ∈ L'.positions, Label.IsInstance (L'.item p) (ℓ p) := by
  obtain ⟨hpos, σ, hσ⟩ := h
  constructor
  · intro hL p hp
    have hpL : p ∈ L.positions := hpos ▸ hp
    rw [hσ p hpL]
    exact (hL p hpL).of_isInstance (Item.isInstance_rename σ _)
  · intro hL' p hp
    have hpL' : p ∈ L'.positions := hpos ▸ hp
    have he : L.item p = (L'.item p).rename σ.symm := by rw [hσ p hp, Item.rename_perm_symm]
    rw [he]
    exact (hL' p hpL').of_isInstance (Item.isInstance_rename _ _)

/-- **(W1)** for a configuration on positions with a label at each position (Paper II at main
0e8f3800, Definition 2.2, ALG-003): every value is an instance of its label. -/
def LabelledBy (C : PlacedConfiguration Symbol Pos) (ℓ : Pos → Label Symbol) : Prop :=
  Quotient.liftOn C (fun L => ∀ p ∈ L.positions, Label.IsInstance (L.item p) (ℓ p))
    fun _ _ h => propext (labelledBy_congr ℓ h)

theorem labelledBy_mk {L : PlacedList Symbol Pos} {ℓ : Pos → Label Symbol} :
    (mk L).LabelledBy ℓ ↔ ∀ p ∈ L.positions, Label.IsInstance (L.item p) (ℓ p) :=
  Iff.rfl

theorem LabelledBy.congr {C : PlacedConfiguration Symbol Pos} {ℓ ℓ' : Pos → Label Symbol}
    (h : C.LabelledBy ℓ) (hℓ : ∀ p ∈ C.positions, ℓ p = ℓ' p) : C.LabelledBy ℓ' := by
  induction C using ind with
  | h L => exact fun p hp => hℓ p hp ▸ h p hp

theorem LabelledBy.smul {C : PlacedConfiguration Symbol Pos} {ℓ : Pos → Label Symbol}
    (h : C.LabelledBy ℓ) (π : Equiv.Perm Pos) : (π • C).LabelledBy fun p => ℓ (π.symm p) := by
  induction C using ind with
  | h L => exact fun p hp => h _ (PlacedList.mem_transport_positions.1 hp)

theorem labelledBy_one (ℓ : Pos → Label Symbol) :
    (1 : PlacedConfiguration Symbol Pos).LabelledBy ℓ :=
  fun p hp => absurd hp (Finset.notMem_empty p)

variable [DecidableEq Pos]

theorem LabelledBy.mul {C C' : PlacedConfiguration Symbol Pos} {ℓ ℓ' : Pos → Label Symbol}
    (h : C.LabelledBy ℓ) (h' : C'.LabelledBy ℓ') :
    (C * C').LabelledBy fun p => if p ∈ C.positions then ℓ p else ℓ' p := by
  induction C using ind with
  | h L =>
    induction C' using ind with
    | h L₀ =>
      obtain ⟨L', hL', hap⟩ := exists_apart L L₀
      rw [← hL'] at h' ⊢
      rw [mk_mul_mk_of_apart hap]
      intro p hp
      simp only [positions_mk, PlacedList.glue]
      by_cases hpL : p ∈ L.positions
      · simp only [hpL, ↓reduceIte]
        exact h p hpL
      · simp only [hpL, ↓reduceIte]
        exact h' p ((Finset.mem_union.1 hp).resolve_left hpL)

/-- A contraction keeps (W1): its values are instances of the values contracted. -/
theorem LabelledBy.of_contract {C D : PlacedConfiguration Symbol Pos} {ℓ : Pos → Label Symbol}
    (h : C.LabelledBy ℓ) {N : Finset (Sym2 Pos)} (hD : C.contract N = some D) : D.LabelledBy ℓ := by
  induction C using ind with
  | h L =>
    obtain ⟨-, θ, -, rfl⟩ := PlacedList.eq_of_contractRep_eq_some hD
    intro p hp
    exact (h p (Finset.mem_sdiff.1 hp).1).of_isInstance (Item.isInstance_subst θ _)

end PlacedConfiguration

/-! ## Labelled configurations on positions -/

/-- A *labelled configuration on positions in `Pos`* (Paper II at main 0e8f3800, Definition 2.2,
ALG-003, and Proposition 3.17(1), ALG-023): the configuration of its values, a list on positions up
to one renaming, with a label at each position, `Label.off` off the positions, such that every
value is an instance of its label (W1). It is a labelled list on positions up to variants fixing
positions (`PlacedLabelledList.toConfiguration_eq_iff`). -/
@[ext]
structure PlacedLabelledConfiguration (Symbol : Type u) (Pos : Type v) where
  /-- The configuration of the values. -/
  values : PlacedConfiguration Symbol Pos
  /-- The label at each position. -/
  label : Pos → Label Symbol
  label_eq_off : ∀ p ∉ values.positions, label p = Label.off
  labelledBy : values.LabelledBy label

namespace PlacedLabelledConfiguration

variable {Pos : Type v}

/-- The positions of a labelled configuration: its occurrences. -/
def positions (C : PlacedLabelledConfiguration Symbol Pos) : Finset Pos := C.values.positions

/-! ### Transport -/

/-- Permutations of `Pos` transport labelled configurations, values and labels together. -/
instance : MulAction (Equiv.Perm Pos) (PlacedLabelledConfiguration Symbol Pos) where
  smul π C := ⟨π • C.values, fun p => C.label (π.symm p), fun p hp => C.label_eq_off _ fun h =>
      hp (by rw [PlacedConfiguration.positions_smul]; exact Finset.mem_map_equiv.2 h),
    C.labelledBy.smul π⟩
  one_smul C := PlacedLabelledConfiguration.ext (one_smul _ C.values) rfl
  mul_smul π π' C := PlacedLabelledConfiguration.ext (mul_smul π π' C.values) rfl

@[simp] theorem smul_values (π : Equiv.Perm Pos) (C : PlacedLabelledConfiguration Symbol Pos) :
    (π • C).values = π • C.values := rfl

@[simp] theorem smul_label (π : Equiv.Perm Pos) (C : PlacedLabelledConfiguration Symbol Pos)
    (p : Pos) :
    (π • C).label p = C.label (π.symm p) := rfl

theorem positions_smul (π : Equiv.Perm Pos) (C : PlacedLabelledConfiguration Symbol Pos) :
    (π • C).positions = C.positions.map π.toEmbedding :=
  PlacedConfiguration.positions_smul π C.values

theorem label_smul (π : Equiv.Perm Pos) (C : PlacedLabelledConfiguration Symbol Pos) (p : Pos) :
    (π • C).label (π p) = C.label p := by
  rw [smul_label, Equiv.symm_apply_apply]

theorem smul_eq_self {π : Equiv.Perm Pos} {C : PlacedLabelledConfiguration Symbol Pos}
    (h : ∀ p ∈ C.positions, π p = p) : π • C = C := by
  refine PlacedLabelledConfiguration.ext (PlacedConfiguration.smul_eq_self h) (funext fun p => ?_)
  rw [smul_label]
  by_cases hp : p ∈ C.positions
  · have hfix : π.symm p = p := by
      rw [Equiv.symm_apply_eq]
      exact (h p hp).symm
    rw [hfix]
  · have hp' : π.symm p ∉ C.positions := fun h' => hp (by
      have hfix := h _ h'
      rw [Equiv.apply_symm_apply] at hfix
      rwa [← hfix] at h')
    rw [C.label_eq_off _ hp, C.label_eq_off _ hp']

/-! ### The product -/

/-- The configuration on no position, the unit of the product. -/
instance : One (PlacedLabelledConfiguration Symbol Pos) :=
  ⟨⟨1, fun _ => Label.off, fun _ _ => rfl, PlacedConfiguration.labelledBy_one _⟩⟩

@[simp] theorem one_values : (1 : PlacedLabelledConfiguration Symbol Pos).values = 1 := rfl

@[simp] theorem one_label (p : Pos) :
    (1 : PlacedLabelledConfiguration Symbol Pos).label p = Label.off :=
  rfl

theorem positions_one : (1 : PlacedLabelledConfiguration Symbol Pos).positions = ∅ := rfl

variable [DecidableEq Pos]

/-- The product of two labelled configurations (Paper II at main 0e8f3800, Definition 2.2,
ALG-003): the values side by side after renaming apart, and the labels kept. On labelled
configurations with disjoint positions it is Paper II's product; on others the first factor
wins. -/
instance : Mul (PlacedLabelledConfiguration Symbol Pos) where
  mul C C' := ⟨C.values * C'.values,
    fun p => if p ∈ C.values.positions then C.label p else C'.label p, fun p hp => by
      rw [PlacedConfiguration.positions_mul, Finset.mem_union, not_or] at hp
      rw [ite_eq_right hp.1, C'.label_eq_off _ hp.2],
    C.labelledBy.mul C'.labelledBy⟩

@[simp] theorem mul_values (C C' : PlacedLabelledConfiguration Symbol Pos) :
    (C * C').values = C.values * C'.values := rfl

theorem mul_label (C C' : PlacedLabelledConfiguration Symbol Pos) (p : Pos) :
    (C * C').label p = if p ∈ C.positions then C.label p else C'.label p := rfl

theorem positions_mul (C C' : PlacedLabelledConfiguration Symbol Pos) :
    (C * C').positions = C.positions ∪ C'.positions :=
  PlacedConfiguration.positions_mul C.values C'.values

theorem label_mul_of_mem_left {C C' : PlacedLabelledConfiguration Symbol Pos} {p : Pos}
    (hp : p ∈ C.positions) : (C * C').label p = C.label p := by
  rw [mul_label, ite_eq_left hp]

theorem label_mul_of_mem_right {C C' : PlacedLabelledConfiguration Symbol Pos} {p : Pos}
    (hp : p ∉ C.positions) : (C * C').label p = C'.label p := by
  rw [mul_label, ite_eq_right hp]

theorem smul_mul (π : Equiv.Perm Pos) (C C' : PlacedLabelledConfiguration Symbol Pos) :
    π • (C * C') = π • C * π • C' := by
  refine PlacedLabelledConfiguration.ext (PlacedConfiguration.smul_mul π C.values C'.values)
    (funext fun p => ?_)
  simp only [smul_label, mul_label, positions_smul, Finset.mem_map_equiv]

theorem mul_comm_of_disjoint {C C' : PlacedLabelledConfiguration Symbol Pos}
    (h : Disjoint C.positions C'.positions) : C * C' = C' * C := by
  refine PlacedLabelledConfiguration.ext (PlacedConfiguration.mul_comm_of_disjoint h)
    (funext fun p => ?_)
  rw [mul_label, mul_label]
  by_cases hp : p ∈ C.positions
  · rw [ite_eq_left hp, ite_eq_right (Finset.disjoint_left.1 h hp)]
  · rw [ite_eq_right hp]
    by_cases hp' : p ∈ C'.positions
    · rw [ite_eq_left hp']
    · rw [ite_eq_right hp', C.label_eq_off _ hp, C'.label_eq_off _ hp']

theorem mul_assoc (C C' C'' : PlacedLabelledConfiguration Symbol Pos) :
    C * C' * C'' = C * (C' * C'') := by
  refine PlacedLabelledConfiguration.ext
    (PlacedConfiguration.mul_assoc C.values C'.values C''.values)
    (funext fun p => ?_)
  simp only [mul_label, positions_mul, Finset.mem_union]
  by_cases hp : p ∈ C.positions
  · simp only [hp, true_or, ↓reduceIte]
  · by_cases hp' : p ∈ C'.positions <;> simp [hp, hp']

theorem one_mul (C : PlacedLabelledConfiguration Symbol Pos) : 1 * C = C :=
  PlacedLabelledConfiguration.ext (PlacedConfiguration.one_mul C.values) (funext fun p => by
    rw [mul_label, positions_one, ite_eq_right (Finset.notMem_empty p)])

/-! ### Contraction -/

/-- The residual of a contraction of the values of `C`: the values `D`, with the labels of `C`
kept at the positions of `D`. -/
def residual (C : PlacedLabelledConfiguration Symbol Pos) (D : PlacedConfiguration Symbol Pos)
    (hD : ∃ N, C.values.contract N = some D) : PlacedLabelledConfiguration Symbol Pos :=
  ⟨D, fun p => if p ∈ D.positions then C.label p else Label.off, fun _ hp => ite_eq_right hp, by
    obtain ⟨N, hN⟩ := hD
    exact (C.labelledBy.of_contract hN).congr fun p hp => (ite_eq_left hp).symm⟩

theorem residual_congr (C : PlacedLabelledConfiguration Symbol Pos)
    {D D' : PlacedConfiguration Symbol Pos}
    (hD : ∃ N, C.values.contract N = some D) (hD' : ∃ N, C.values.contract N = some D')
    (h : D = D') : C.residual D hD = C.residual D' hD' := by
  subst h
  rfl

open Classical in
/-- **Contraction along a set of pairs** (Paper II at main 0e8f3800, Definition 2.3, ALG-004):
when the values contract along the pairs (`PlacedConfiguration.contract`: the pairs lie in the
positions and their equations have a unifier, and then a principal unifier is applied to the
values), the labelled configuration of the positions outside the pairs, with the values contracted
and the labels kept; otherwise nothing. -/
noncomputable def contract (C : PlacedLabelledConfiguration Symbol Pos) (N : Finset (Sym2 Pos)) :
    Option (PlacedLabelledConfiguration Symbol Pos) :=
  if h : ∃ D, C.values.contract N = some D then some (C.residual h.choose ⟨N, h.choose_spec⟩)
  else none

theorem contract_of_values_eq_some {C : PlacedLabelledConfiguration Symbol Pos}
    {N : Finset (Sym2 Pos)}
    {D : PlacedConfiguration Symbol Pos} (hD : C.values.contract N = some D) :
    C.contract N = some (C.residual D ⟨N, hD⟩) := by
  have h : ∃ D, C.values.contract N = some D := ⟨D, hD⟩
  rw [contract, dite_eq_left h]
  exact congrArg some (C.residual_congr _ _ (Option.some.inj (h.choose_spec.symm.trans hD)))

theorem contract_of_values_eq_none {C : PlacedLabelledConfiguration Symbol Pos}
    {N : Finset (Sym2 Pos)}
    (h : C.values.contract N = none) : C.contract N = none := by
  rw [contract, dite_eq_right]
  rintro ⟨D, hD⟩
  rw [h] at hD
  exact (Option.some_ne_none D) hD.symm

/-- The values of a contraction are the contraction of the values. -/
theorem map_values_contract (C : PlacedLabelledConfiguration Symbol Pos) (N : Finset (Sym2 Pos)) :
    (C.contract N).map values = C.values.contract N := by
  cases h : C.values.contract N with
  | none => rw [contract_of_values_eq_none h, Option.map_none]
  | some D =>
    rw [contract_of_values_eq_some h]
    rfl

theorem eq_residual_of_contract_eq_some {C E : PlacedLabelledConfiguration Symbol Pos}
    {N : Finset (Sym2 Pos)} (h : C.contract N = some E) :
    ∃ hE : C.values.contract N = some E.values, E = C.residual E.values ⟨N, hE⟩ := by
  have hE : C.values.contract N = some E.values := by
    rw [← map_values_contract, h, Option.map_some]
  exact ⟨hE, Option.some.inj (h.symm.trans (contract_of_values_eq_some hE))⟩

/-- The positions of a contraction are those outside the pairs. -/
theorem positions_of_contract_eq_some {C E : PlacedLabelledConfiguration Symbol Pos}
    {N : Finset (Sym2 Pos)} (h : C.contract N = some E) :
    E.positions = C.positions \ pairSupport N := by
  obtain ⟨hE, -⟩ := eq_residual_of_contract_eq_some h
  exact PlacedConfiguration.positions_of_contract_eq_some hE

/-- **(C1)** for labelled configurations (Paper II at main 0e8f3800, Proposition 3.17(1),
ALG-023): a contraction keeps the labels. -/
theorem label_of_contract_eq_some {C E : PlacedLabelledConfiguration Symbol Pos}
    {N : Finset (Sym2 Pos)} (h : C.contract N = some E) {p : Pos} (hp : p ∈ E.positions) :
    E.label p = C.label p := by
  obtain ⟨hE, hEq⟩ := eq_residual_of_contract_eq_some h
  rw [hEq]
  exact ite_eq_left hp

/-- **(C2)** for labelled configurations: `(π • C)/(πN) = π • (C/N)`, for every set of pairs. -/
theorem contract_smul (π : Equiv.Perm Pos) (C : PlacedLabelledConfiguration Symbol Pos)
    (N : Finset (Sym2 Pos)) :
    (π • C).contract (N.image (Sym2.map π)) = (C.contract N).map (π • ·) := by
  have hv := PlacedConfiguration.contract_smul π C.values N
  cases hD : C.values.contract N with
  | none =>
    rw [hD, Option.map_none] at hv
    rw [contract_of_values_eq_none hv, contract_of_values_eq_none hD, Option.map_none]
  | some D =>
    rw [hD, Option.map_some] at hv
    rw [contract_of_values_eq_some hv, contract_of_values_eq_some hD, Option.map_some]
    refine congrArg some (PlacedLabelledConfiguration.ext rfl (funext fun p => ?_))
    simp only [residual, smul_label, PlacedConfiguration.positions_smul,
      Finset.mem_map_equiv]

/-- **(C3)** for labelled configurations: `(C C')/N = (C/N) C'` for every set of pairs `N` in the
positions of `C`, when `C` and `C'` have disjoint positions. -/
theorem contract_mul {C C' : PlacedLabelledConfiguration Symbol Pos} {N : Finset (Sym2 Pos)}
    (hd : Disjoint C.positions C'.positions) (hN : pairSupport N ⊆ C.positions) :
    (C * C').contract N = (C.contract N).map (· * C') := by
  have hv := PlacedConfiguration.contract_mul hd hN
  cases hD : C.values.contract N with
  | none =>
    rw [hD, Option.map_none] at hv
    rw [contract_of_values_eq_none (C := C * C') hv, contract_of_values_eq_none hD, Option.map_none]
  | some D =>
    rw [hD, Option.map_some] at hv
    rw [contract_of_values_eq_some (C := C * C') hv, contract_of_values_eq_some hD,
      Option.map_some]
    refine congrArg some (PlacedLabelledConfiguration.ext rfl (funext fun p => ?_))
    have hDpos : D.positions = C.positions \ pairSupport N :=
      PlacedConfiguration.positions_of_contract_eq_some hD
    simp only [residual, mul_label, positions, PlacedConfiguration.positions_mul, hDpos,
      Finset.mem_union, Finset.mem_sdiff]
    by_cases hp : p ∈ C.values.positions
    · by_cases hpN : p ∈ pairSupport N
      · have hp' : p ∉ C'.values.positions := Finset.disjoint_left.1 hd hp
        simp [hp, hpN, hp', C'.label_eq_off]
      · simp [hp, hpN]
    · by_cases hp' : p ∈ C'.values.positions
      · simp [hp, hp']
      · simp [hp, hp', C'.label_eq_off]

/-- **(C4)**, first part, for labelled configurations: `C/∅ = C`. -/
theorem contract_empty (C : PlacedLabelledConfiguration Symbol Pos) : C.contract ∅ = some C := by
  rw [contract_of_values_eq_some (PlacedConfiguration.contract_empty C.values)]
  refine congrArg some (PlacedLabelledConfiguration.ext rfl (funext fun p => ?_))
  by_cases hp : p ∈ C.values.positions
  · exact ite_eq_left hp
  · exact (ite_eq_right hp).trans (C.label_eq_off p hp).symm

/-- **(C4)**, second part, for labelled configurations: `C/(N ∪ N') = (C/N)/N'` for all sets of
pairs `N` and `N'` whose positions are disjoint. -/
theorem contract_union (C : PlacedLabelledConfiguration Symbol Pos) {N N' : Finset (Sym2 Pos)}
    (h : Disjoint (pairSupport N) (pairSupport N')) :
    C.contract (N ∪ N') = (C.contract N).bind fun D => D.contract N' := by
  have hv := PlacedConfiguration.contract_union C.values h
  cases hD : C.values.contract N with
  | none =>
    rw [hD, Option.bind_none] at hv
    rw [contract_of_values_eq_none hv, contract_of_values_eq_none hD, Option.bind_none]
  | some D =>
    rw [hD, Option.bind_some] at hv
    rw [contract_of_values_eq_some hD, Option.bind_some]
    cases hE : D.contract N' with
    | none =>
      rw [hE] at hv
      rw [contract_of_values_eq_none hv, contract_of_values_eq_none (C := C.residual D ⟨N, hD⟩) hE]
    | some E =>
      rw [hE] at hv
      rw [contract_of_values_eq_some hv, contract_of_values_eq_some (C := C.residual D ⟨N, hD⟩) hE]
      refine congrArg some (PlacedLabelledConfiguration.ext rfl (funext fun p => ?_))
      have hEpos : E.positions = D.positions \ pairSupport N' :=
        PlacedConfiguration.positions_of_contract_eq_some hE
      simp only [residual]
      by_cases hp : p ∈ E.positions
      · have hpD : p ∈ D.positions := by rw [hEpos] at hp; exact (Finset.mem_sdiff.1 hp).1
        simp [hp, hpD]
      · simp [hp]

end PlacedLabelledConfiguration

/-! ## Labelled lists on positions -/

/-- A *labelled list on positions* (Paper II at main 0e8f3800, Definition 2.2, ALG-003): a finite
set of positions with a labelled expression at each, a value and a label, the value an instance of
the label (W1). The values share their variables; each label has variables of its own. -/
structure PlacedLabelledList (Symbol : Type u) (Pos : Type v) where
  /-- The values, on the positions. -/
  values : PlacedList Symbol Pos
  /-- The label at each position. -/
  label : Pos → Item Symbol
  isInstance : ∀ p ∈ values.positions, Item.IsInstance (values.item p) (label p)

namespace PlacedLabelledList

variable {Pos : Type v}

/-- Two labelled lists on positions are *variants fixing positions* (Paper II, Definition 2.2):
they have the same positions, one renaming of the values carries the values of one onto those of
the other, and a renaming of each label carries it onto the other's label. -/
def Variant (L L' : PlacedLabelledList Symbol Pos) : Prop :=
  L.values.Variant L'.values ∧ ∀ p ∈ L.values.positions, Item.Renaming (L.label p) (L'.label p)

open Classical in
/-- The labelled configuration of a labelled list on positions. -/
noncomputable def toConfiguration (L : PlacedLabelledList Symbol Pos) :
    PlacedLabelledConfiguration Symbol Pos :=
  ⟨PlacedConfiguration.mk L.values,
    fun p => if p ∈ L.values.positions then Label.mk (L.label p) else Label.off,
    fun p hp => ite_eq_right hp,
    fun p hp => by
      simp only [hp, ↓reduceIte]
      exact L.isInstance p hp⟩

/-- **Labelled configurations are labelled lists up to variants fixing positions** (Paper II at main
0e8f3800, Proposition 3.17(1), ALG-023). -/
theorem toConfiguration_eq_iff {L L' : PlacedLabelledList Symbol Pos} :
    L.toConfiguration = L'.toConfiguration ↔ L.Variant L' := by
  constructor
  · intro h
    have hv : PlacedConfiguration.mk L.values = PlacedConfiguration.mk L'.values :=
      congrArg PlacedLabelledConfiguration.values h
    have hvar := PlacedConfiguration.mk_eq_mk.1 hv
    refine ⟨hvar, fun p hp => ?_⟩
    have hl := congrFun (congrArg PlacedLabelledConfiguration.label h) p
    have hp' : p ∈ L'.values.positions := hvar.1 ▸ hp
    simp only [toConfiguration, hp, hp', ↓reduceIte] at hl
    exact Label.mk_eq_mk.1 hl
  · rintro ⟨hvar, hlab⟩
    refine PlacedLabelledConfiguration.ext (PlacedConfiguration.mk_eq_mk.2 hvar)
      (funext fun p => ?_)
    by_cases hp : p ∈ L.values.positions
    · have hp' : p ∈ L'.values.positions := hvar.1 ▸ hp
      simp only [toConfiguration, hp, hp', ↓reduceIte]
      exact Label.mk_eq_mk.2 (hlab p hp)
    · have hp' : p ∉ L'.values.positions := hvar.1 ▸ hp
      simp only [toConfiguration, hp, hp', ↓reduceIte]

/-- Every labelled configuration on positions is that of a labelled list on positions. -/
theorem exists_toConfiguration_eq (C : PlacedLabelledConfiguration Symbol Pos) :
    ∃ L : PlacedLabelledList Symbol Pos, L.toConfiguration = C := by
  obtain ⟨V, ℓ, hoff, hW⟩ := C
  induction V using PlacedConfiguration.ind with
  | h L =>
    refine ⟨⟨L, fun p => (ℓ p).out, fun p hp => ?_⟩, PlacedLabelledConfiguration.ext rfl
      (funext fun p => ?_)⟩
    · have h := hW p hp
      rw [← Quotient.out_eq (ℓ p)] at h
      exact h
    · by_cases hp : p ∈ L.positions
      · simp only [toConfiguration, hp, ↓reduceIte]
        exact Quotient.out_eq (ℓ p)
      · simp only [toConfiguration, hp, ↓reduceIte]
        exact (hoff p hp).symm

end PlacedLabelledList

namespace PlacedList

variable {Pos : Type v}

/-- A list on positions *labelled by itself* (Paper II at main 0e8f3800, Definition 2.2,
ALG-003): `[e_1, …, e_n]` labelled as `[e_1/e_1, …, e_n/e_n]`, each value its own label. Its
labelled configuration is `L.labelSelf.toConfiguration`. The same for one expression is
`LabelledExpression.self` (`LabelledConfiguration.lean`), and for one expression on one position
`PlacedLabelledConfiguration.single` (`LabelledContractionSystem.lean`). -/
def labelSelf (L : PlacedList Symbol Pos) : PlacedLabelledList Symbol Pos :=
  ⟨L, L.item, fun p _ => Item.isInstance_refl (L.item p)⟩

end PlacedList

end Contraction
