import TranscendentalSyntax.Execution.Execution
import TranscendentalSyntax.Interactions.Invariance
import TranscendentalSyntax.Interactions.Occurrences
import TranscendentalSyntax.Interactions.Slots
import TranscendentalSyntax.Interactions.Variants

/-!
# Enriched objects and their execution

Section 5 of the paper (branch `paper/compositionality`) executes *enriched objects*: clauses
whose items carry labels, with extra obligations, a set of literals. This module states its
definitions in the library's terms, for the paper's items F45 to F50, and proves the facts
they rest on.

* **Labelled items and clauses** (the paper's Definition `def:enriched`, items 1 and 2). A
  labelled item `(y ∣ ℓ)` pairs a value with a label of which the value is an instance, the
  paper's (W1), which is part of the structure (`LabelledItem`). A labelled clause is a list of
  them (`LabelledClause`). Labelled clauses are compared as *variants*: the values substituted
  jointly, the labels kept, and the items permuted (`LabelledClause.Variant`).
* **Enriched objects** (`def:enriched`, item 3): a family of labelled clauses and its extra
  obligations, a set of literals (`EnrichedObject`). The obligations are the literal labels and
  the extra obligations (`EnrichedObject.Obligation`).
* **Execution** (`def:enriched-execution`). An interaction over an enriched object is an
  interaction over its values, admissible on the values: each link joins two complementary
  literals. The paper reads edges on labels; for solvable interactions the two readings agree
  (`EnrichedObject.admissible_labels_iff`), because the equation of a link between
  complementary labels whose values are not complementary has no solution
  (`Interaction.complementary_of_solvable`). An interaction is *complete* when every occurrence
  whose label is *required*, with its symbol selected and complementary to an obligation
  (`EnrichedObject.Required`), is linked (`EnrichedObject.Complete`): the paper's saturation
  relative to the obligations. The execution is the quotient of the accepted interactions by
  isomorphism (`EnrichedExecution`), on the pattern of `Execution`.
* **Residuals.** The residual of an interaction is its resolvent as values, with the labels of
  its unlinked occurrences kept (`EnrichedObject.residual`, `EnrichedObject.residual_values`).
  Isomorphic solvable interactions have variant residuals (`EnrichedObject.residual_variant`):
  the labelled form of `Interaction.Iso.resolvent_variant`, proved from the same transport of
  unlinked occurrences (`Interaction.Iso.unlinked_perm`) and of unifiers
  (`Interaction.Iso.solves_rename`). So the residual of a class does not depend on its
  representative, up to variance (`EnrichedExecution.residual_mk`).
* **Operations** (`def:enriched`, item 4, and `def:hiding`, items 1 and 2). The embedding
  `ι(P)` labels each item by itself (`EnrichedObject.embed`). The union puts two families side
  by side (`EnrichedObject.union`), and the embedding commutes with it
  (`EnrichedObject.embed_union`). Hiding the symbols `A` keeps one labelled clause for each
  class, the residual of its representative, and takes all the obligations as its extra
  obligations (`EnrichedObject.hide`), so it keeps the obligations
  (`EnrichedObject.obligation_hide`). The enriched execution `Exh_P(Ψ)` of a module is
  `EnrichedObject.ofModule`.
* **Contexts and readings** (`def:ctx-equiv`). An admissible context for the
  private symbols `P` has no obligation with a symbol in `P` (`EnrichedObject.Avoids`), hence
  no such value (`EnrichedObject.Avoids.not_mem_values`). Two executions have the same
  resolvents (`EnrichedObject.ResolventsAgree`) or the same counts
  (`EnrichedObject.CountsAgree`), the paper's two readings `≃_E` and `≃_#`; the contextual
  equivalences `≡E` and `≡N` are `EnrichedObject.ContextEquivE` and
  `EnrichedObject.ContextEquivN`. Isomorphic enriched objects (`EnrichedObject.Isomorphic`,
  item 3) have a bijection of indices carrying each labelled clause to a variant, and equal
  extra obligations.

The paper's Proposition `prop:embedding` (F45) is proved in `Execution/Labelled/Embedding`,
and its Proposition `prop:union` in `Execution/Labelled/Union`.

**Deviations from the paper.** The obligations that are not labels are a set of literals, not
of rays up to renaming: a term requires nothing, which is the paper's inertness of uncoloured
templates, and complementarity does not depend on names, so no quotient is needed. Labels are
never renamed: each keeps the variables of the item it came from and is read only through
complementarity and instances. So residuals are compared as variants with equal labels, which
refines the paper's isomorphism of labelled stars (`def:ctx-equiv`, item 3). Links are read on
values, as above.
-/

namespace TranscendentalSyntax

universe u v

variable {Symbol : Type v}

/-! ## Labelled items and labelled clauses -/

/-- A *labelled item* `(y ∣ ℓ)`: a *value* `y` and a *label* `ℓ`, where the value is an
instance of the label. So both are terms, or both are literals with the same sign and symbol.
Execution instantiates values and never changes labels. In the paper this is a labelled ray,
and the instance condition is its (W1) (Definition `def:enriched`, item 1). -/
structure LabelledItem (Symbol : Type v) where
  /-- The value, which execution instantiates. -/
  value : Item Symbol
  /-- The label, which execution keeps. -/
  label : Item Symbol
  /-- The value is an instance of the label: the paper's (W1). -/
  isInstance : ∃ σ : Nat → Term Symbol, label.subst σ = value

namespace LabelledItem

theorem ext {l l' : LabelledItem Symbol} (hv : l.value = l'.value) (hl : l.label = l'.label) :
    l = l' := by
  cases l
  cases l'
  cases hv
  cases hl
  rfl

/-- An item labelled by itself. -/
def self (x : Item Symbol) : LabelledItem Symbol where
  value := x
  label := x
  isInstance := ⟨Term.var, Item.subst_var x⟩

/-- Apply a substitution to the value and keep the label. -/
def instantiate (ρ : Nat → Term Symbol) (l : LabelledItem Symbol) : LabelledItem Symbol where
  value := l.value.subst ρ
  label := l.label
  isInstance := by
    obtain ⟨σ, h⟩ := l.isInstance
    exact ⟨fun y => (σ y).subst ρ, by rw [← Item.subst_comp, h]⟩

@[simp] theorem self_value (x : Item Symbol) : (self x).value = x := rfl

@[simp] theorem self_label (x : Item Symbol) : (self x).label = x := rfl

@[simp] theorem instantiate_value (ρ : Nat → Term Symbol) (l : LabelledItem Symbol) :
    (l.instantiate ρ).value = l.value.subst ρ := rfl

@[simp] theorem instantiate_label (ρ : Nat → Term Symbol) (l : LabelledItem Symbol) :
    (l.instantiate ρ).label = l.label := rfl

theorem instantiate_instantiate (ρ σ : Nat → Term Symbol) (l : LabelledItem Symbol) :
    (l.instantiate ρ).instantiate σ = l.instantiate (fun y => (ρ y).subst σ) :=
  ext (Item.subst_comp ρ σ l.value) rfl

/-- The label of a literal value is a literal of which the value is an instance. -/
theorem label_of_value {l : LabelledItem Symbol} {a : Literal Symbol}
    (h : l.value = .literal a) : ∃ b σ, l.label = .literal b ∧ b.subst σ = a := by
  obtain ⟨σ, hσ⟩ := l.isInstance
  rw [h] at hσ
  cases hl : l.label with
  | term t =>
      rw [hl] at hσ
      cases hσ
  | literal b =>
      rw [hl] at hσ
      exact ⟨b, σ, rfl, Item.literal.inj hσ⟩

/-- The value of a literal label is an instance of it. -/
theorem value_of_label {l : LabelledItem Symbol} {b : Literal Symbol}
    (h : l.label = .literal b) : ∃ σ, l.value = .literal (b.subst σ) := by
  obtain ⟨σ, hσ⟩ := l.isInstance
  rw [h] at hσ
  exact ⟨σ, hσ.symm⟩

end LabelledItem

/-- A labelled clause: a list of labelled items. The values of its items share the
variables of the clause; each label is read only up to its own renaming, through
complementarity and instances. In the paper this is a labelled star (Definition
`def:enriched`, item 2). -/
abbrev LabelledClause (Symbol : Type v) := List (LabelledItem Symbol)

namespace LabelledClause

/-- The values of a labelled clause, as a clause. -/
def values (c : LabelledClause Symbol) : Clause Symbol :=
  c.map LabelledItem.value

/-- The labels of a labelled clause, as a clause. -/
def labels (c : LabelledClause Symbol) : Clause Symbol :=
  c.map LabelledItem.label

/-- Apply one substitution to all the values of a labelled clause. -/
def instantiate (ρ : Nat → Term Symbol) (c : LabelledClause Symbol) : LabelledClause Symbol :=
  c.map (LabelledItem.instantiate ρ)

/-- `c'` is an instance of `c`: one substitution of the values, the same labels, and a
permutation of the items. -/
def InstanceOf (c c' : LabelledClause Symbol) : Prop :=
  ∃ ρ : Nat → Term Symbol, (c.instantiate ρ).Perm c'

/-- Variants of labelled clauses: each is an instance of the other. This refines the paper's
isomorphism of labelled stars (Definition `def:ctx-equiv`, item 3), whose labels may also be
renamed: here labels are kept, never renamed. -/
def Variant (c c' : LabelledClause Symbol) : Prop :=
  InstanceOf c c' ∧ InstanceOf c' c

theorem instantiate_instantiate (ρ σ : Nat → Term Symbol) (c : LabelledClause Symbol) :
    (c.instantiate ρ).instantiate σ = c.instantiate (fun y => (ρ y).subst σ) := by
  simp [instantiate, LabelledItem.instantiate_instantiate, Function.comp_def]

theorem values_instantiate (ρ : Nat → Term Symbol) (c : LabelledClause Symbol) :
    (c.instantiate ρ).values = c.values.subst ρ := by
  simp [values, instantiate, Clause.subst, Function.comp_def]

theorem labels_instantiate (ρ : Nat → Term Symbol) (c : LabelledClause Symbol) :
    (c.instantiate ρ).labels = c.labels := by
  simp [labels, instantiate, Function.comp_def]

theorem instantiate_var (c : LabelledClause Symbol) : c.instantiate Term.var = c := by
  have h : LabelledItem.instantiate (Symbol := Symbol) Term.var = id :=
    funext fun l => LabelledItem.ext (Item.subst_var l.value) rfl
  simp [instantiate, h]

theorem InstanceOf.refl (c : LabelledClause Symbol) : InstanceOf c c :=
  ⟨Term.var, by rw [instantiate_var]⟩

theorem InstanceOf.of_perm {c c' : LabelledClause Symbol} (h : c.Perm c') : InstanceOf c c' :=
  ⟨Term.var, by rw [instantiate_var]; exact h⟩

theorem InstanceOf.trans {c c' c'' : LabelledClause Symbol} (h : InstanceOf c c')
    (h' : InstanceOf c' c'') : InstanceOf c c'' := by
  obtain ⟨ρ, hρ⟩ := h
  obtain ⟨σ, hσ⟩ := h'
  refine ⟨fun y => (ρ y).subst σ, ?_⟩
  rw [← instantiate_instantiate]
  exact (hρ.map (LabelledItem.instantiate σ)).trans hσ

/-- The values of an instance are an instance of the values. -/
theorem InstanceOf.values {c c' : LabelledClause Symbol} (h : InstanceOf c c') :
    Clause.InstanceOf c.values c'.values := by
  obtain ⟨ρ, hρ⟩ := h
  refine ⟨ρ, ?_⟩
  rw [← values_instantiate]
  exact hρ.map LabelledItem.value

/-- The labels of an instance are a permutation of the labels. -/
theorem InstanceOf.labels {c c' : LabelledClause Symbol} (h : InstanceOf c c') :
    c.labels.Perm c'.labels := by
  obtain ⟨ρ, hρ⟩ := h
  rw [← labels_instantiate ρ]
  exact hρ.map LabelledItem.label

theorem Variant.refl (c : LabelledClause Symbol) : Variant c c :=
  ⟨InstanceOf.refl c, InstanceOf.refl c⟩

theorem Variant.symm {c c' : LabelledClause Symbol} (h : Variant c c') : Variant c' c :=
  ⟨h.2, h.1⟩

theorem Variant.trans {c c' c'' : LabelledClause Symbol} (h : Variant c c')
    (h' : Variant c' c'') : Variant c c'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem Variant.of_perm {c c' : LabelledClause Symbol} (h : c.Perm c') : Variant c c' :=
  ⟨InstanceOf.of_perm h, InstanceOf.of_perm h.symm⟩

/-- Variant labelled clauses have variant values. -/
theorem Variant.values {c c' : LabelledClause Symbol} (h : Variant c c') :
    Clause.Variant c.values c'.values :=
  ⟨h.1.values, h.2.values⟩

end LabelledClause

/-! ## Enriched objects -/

/-- An *enriched object*: a family of labelled clauses and its *extra obligations*, a set of
literals. Its *obligations* are the literal labels of its clauses together with its extra
obligations. They present the object's requirement (`EnrichedObject.Required`).

In the paper (Definition `def:enriched`, item 3) the obligations that are not labels are a set
of rays up to renaming, its templates. Here they are a set of literals: a template that is a
term is complementary to nothing, so it requires nothing (the paper's inert uncoloured
templates). Complementarity is invariant under renaming, so no quotient by renaming is needed. -/
structure EnrichedObject (ι : Type u) (Symbol : Type v) where
  /-- The labelled clauses. -/
  clauses : ι → LabelledClause Symbol
  /-- The extra obligations: the obligations beyond the labels, a set of literals. -/
  extraObligations : Literal Symbol → Prop

namespace EnrichedObject

variable {ι : Type u} (X : EnrichedObject ι Symbol)

/-- The values of an enriched object, a family of clauses. Interactions over the object are
interactions over this family. -/
def values : ι → Clause Symbol :=
  fun i => (X.clauses i).values

/-- The labels of an enriched object, a family of clauses. -/
def labels : ι → Clause Symbol :=
  fun i => (X.clauses i).labels

/-- A literal is a label of the object when it labels an item of one of its clauses. -/
def IsLabel (a : Literal Symbol) : Prop :=
  ∃ i, Item.literal a ∈ X.labels i

/-- The obligations: the literal labels and the extra obligations. -/
def Obligation (a : Literal Symbol) : Prop :=
  X.IsLabel a ∨ X.extraObligations a

/-- A literal is *required* on the symbols `A` when its symbol is in `A` and it is
complementary to an obligation. The literals required on `A` are the object's requirement on
`A`, which its obligations present. -/
def Required (A : Symbol → Prop) (a : Literal Symbol) : Prop :=
  A a.symbol ∧ ∃ b, X.Obligation b ∧ a.Complementary b

/-- The labelled item at an occurrence of an interaction over the values, if the occurrence
exists. -/
def labelledAt (δ : Interaction ι) (o : Occurrence) : Option (LabelledItem Symbol) :=
  δ.instances[o.inst]?.bind fun i => (X.clauses i)[o.pos]?

variable {X}

theorem item_values (δ : Interaction ι) (o : Occurrence) :
    δ.item X.values o = (X.labelledAt δ o).map LabelledItem.value := by
  unfold Interaction.item labelledAt
  cases δ.instances[o.inst]? <;> simp [values, LabelledClause.values]

theorem item_labels (δ : Interaction ι) (o : Occurrence) :
    δ.item X.labels o = (X.labelledAt δ o).map LabelledItem.label := by
  unfold Interaction.item labelledAt
  cases δ.instances[o.inst]? <;> simp [labels, LabelledClause.labels]

theorem literal_values_eq_some {δ : Interaction ι} {o : Occurrence} {a : Literal Symbol} :
    δ.literal X.values o = some a ↔
      ∃ l, X.labelledAt δ o = some l ∧ l.value = .literal a := by
  unfold Interaction.literal
  rw [item_values]
  cases X.labelledAt δ o with
  | none => simp
  | some l =>
      cases hv : l.value with
      | term t => simp [hv]
      | literal b => simp [hv]

theorem literal_labels_eq_some {δ : Interaction ι} {o : Occurrence} {a : Literal Symbol} :
    δ.literal X.labels o = some a ↔
      ∃ l, X.labelledAt δ o = some l ∧ l.label = .literal a := by
  unfold Interaction.literal
  rw [item_labels]
  cases X.labelledAt δ o with
  | none => simp
  | some l =>
      cases hv : l.label with
      | term t => simp [hv]
      | literal b => simp [hv]

/-- The literal label at an occurrence holding a literal value: a literal of which the
value is an instance. -/
theorem literal_labels_of_values {δ : Interaction ι} {o : Occurrence} {a : Literal Symbol}
    (h : δ.literal X.values o = some a) :
    ∃ b σ, δ.literal X.labels o = some b ∧ b.subst σ = a := by
  obtain ⟨l, hl, hv⟩ := literal_values_eq_some.mp h
  obtain ⟨b, σ, hb, hσ⟩ := LabelledItem.label_of_value hv
  exact ⟨b, σ, literal_labels_eq_some.mpr ⟨l, hl, hb⟩, hσ⟩

/-- The literal value at an occurrence holding a literal label: an instance of it. -/
theorem literal_values_of_labels {δ : Interaction ι} {o : Occurrence} {b : Literal Symbol}
    (h : δ.literal X.labels o = some b) :
    ∃ σ, δ.literal X.values o = some (b.subst σ) := by
  obtain ⟨l, hl, hb⟩ := literal_labels_eq_some.mp h
  obtain ⟨σ, hσ⟩ := LabelledItem.value_of_label hb
  exact ⟨σ, literal_values_eq_some.mpr ⟨l, hl, hσ⟩⟩

end EnrichedObject

/-! ## Links read on values and on labels -/

namespace Interaction

variable {ι : Type u}

/-- The two literals a link of a solvable interaction joins have a common instance once
renamed apart. So two literals of opposite signs and equal symbols that a link of a solvable
interaction joins are complementary. -/
theorem complementary_of_solvable {P : ι → Clause Symbol} {δ : Interaction ι}
    (h : δ.Solvable P) {l : Link} (hl : l ∈ δ.links) {a b : Literal Symbol}
    (ha : δ.literal P l.1 = some a) (hb : δ.literal P l.2 = some b) (hs : a.sign ≠ b.sign)
    (hf : a.symbol = b.symbol) : a.Complementary b := by
  obtain ⟨ρ, hρ⟩ := h
  have he := hρ _ (mem_equations_of_mem_links (P := P) hl (s := a.arg.rename (slot l.1.inst))
    (t := b.arg.rename (slot l.2.inst)) (by simp [argument, ha]) (by simp [argument, hb]))
  simp only [Term.subst_rename] at he
  exact ⟨hs, hf, _, _, he⟩

end Interaction

namespace EnrichedObject

variable {ι : Type u} {X : EnrichedObject ι Symbol} {A : Symbol → Prop}

/-- An interaction admissible on the values is admissible on the labels: complementary
instances have complementary labels. -/
theorem admissible_labels {δ : Interaction ι} (h : δ.Admissible X.values A) :
    δ.Admissible X.labels A where
  nonempty := h.nonempty
  complementary l hl := by
    obtain ⟨a, b, ha, hb, hA, hab⟩ := h.complementary l hl
    obtain ⟨a', σ, ha', rfl⟩ := literal_labels_of_values ha
    obtain ⟨b', τ, hb', rfl⟩ := literal_labels_of_values hb
    exact ⟨a', b', ha', hb', hA, Literal.Complementary.of_subst hab⟩
  disjoint := h.disjoint
  connected := h.connected

/-- **Links read on labels.** A solvable interaction is admissible on the values exactly when
it is admissible on the labels. The paper's edges join ports with dual labels and its
correctness reads values (Definition `def:enriched-execution`); here links join
complementary values. The two readings keep the same solvable interactions: when two labels
are complementary and the values are not, the link's equation has no solution. -/
theorem admissible_labels_iff {δ : Interaction ι} (hs : δ.Solvable X.values) :
    δ.Admissible X.labels A ↔ δ.Admissible X.values A := by
  refine ⟨fun h => ?_, admissible_labels⟩
  refine ⟨h.nonempty, fun l hl => ?_, h.disjoint, h.connected⟩
  obtain ⟨a, b, ha, hb, hA, hab⟩ := h.complementary l hl
  obtain ⟨σ, ha'⟩ := literal_values_of_labels ha
  obtain ⟨τ, hb'⟩ := literal_values_of_labels hb
  exact ⟨a.subst σ, b.subst τ, ha', hb', hA,
    Interaction.complementary_of_solvable hs hl ha' hb' hab.1 hab.2.1⟩

/-! ## Completeness and acceptance -/

/-- **Enriched completeness** on the symbols `A`: every occurrence whose label is required is
linked. A label is required when its symbol is in `A` and it is complementary to an
obligation. In the paper this is saturation relative to the obligations (Definition
`def:enriched-execution`). -/
def Complete (X : EnrichedObject ι Symbol) (A : Symbol → Prop) (δ : Interaction ι) : Prop :=
  ∀ o a, δ.literal X.labels o = some a → X.Required A a → o ∈ δ.endpoints

/-- The interactions the execution of an enriched object keeps: admissible on `A` and
solvable on the values, and complete. -/
structure Accepted (X : EnrichedObject ι Symbol) (A : Symbol → Prop) (δ : Interaction ι) :
    Prop where
  admissible : δ.Admissible X.values A
  solvable : δ.Solvable X.values
  complete : X.Complete A δ

/-- Isomorphism of accepted interactions. -/
instance acceptedSetoid (X : EnrichedObject ι Symbol) (A : Symbol → Prop) :
    Setoid {δ : Interaction ι // X.Accepted A δ} where
  r δ δ' := Interaction.Isomorphic δ.1 δ'.1
  iseqv := ⟨fun δ => Interaction.Isomorphic.refl δ.1, Interaction.Isomorphic.symm,
    Interaction.Isomorphic.trans⟩

end EnrichedObject

/-- The *execution* of an enriched object on the symbols `A`: its accepted interactions up to
isomorphism. In the paper these are the classes `Cl_A(X)` (Definition
`def:enriched-execution`). -/
def EnrichedExecution {ι : Type u} (X : EnrichedObject ι Symbol) (A : Symbol → Prop) : Type u :=
  Quotient (EnrichedObject.acceptedSetoid X A)

namespace EnrichedExecution

variable {ι : Type u} (X : EnrichedObject ι Symbol) (A : Symbol → Prop)

/-- The class of an accepted interaction. -/
def mk (δ : Interaction ι) (h : X.Accepted A δ) : EnrichedExecution X A :=
  Quotient.mk _ ⟨δ, h⟩

/-- The accepted interaction the execution fixes as the representative of a class. -/
noncomputable def out (κ : EnrichedExecution X A) : {δ : Interaction ι // X.Accepted A δ} :=
  Classical.choose (Quotient.exists_rep κ)

theorem mk_out (κ : EnrichedExecution X A) : Quotient.mk _ (out X A κ) = κ :=
  Classical.choose_spec (Quotient.exists_rep κ)

/-- The representative the execution fixes for a class. -/
noncomputable def rep (κ : EnrichedExecution X A) : Interaction ι :=
  (out X A κ).1

theorem rep_accepted (κ : EnrichedExecution X A) : X.Accepted A (rep X A κ) :=
  (out X A κ).2

theorem mk_rep (κ : EnrichedExecution X A) : mk X A (rep X A κ) (rep_accepted X A κ) = κ :=
  mk_out X A κ

/-- An accepted interaction is isomorphic to the representative of its class. -/
theorem isomorphic_rep (δ : Interaction ι) (h : X.Accepted A δ) :
    Interaction.Isomorphic δ (rep X A (mk X A δ h)) := by
  have := mk_out X A (mk X A δ h)
  exact Interaction.Isomorphic.symm (Quotient.exact this)

theorem mk_eq_mk {δ δ' : Interaction ι} {h : X.Accepted A δ} {h' : X.Accepted A δ'} :
    mk X A δ h = mk X A δ' h' ↔ Interaction.Isomorphic δ δ' :=
  ⟨Quotient.exact, fun e => Quotient.sound e⟩

theorem exists_mk (κ : EnrichedExecution X A) : ∃ δ h, mk X A δ h = κ :=
  ⟨rep X A κ, rep_accepted X A κ, mk_rep X A κ⟩

end EnrichedExecution

/-! ## Residuals -/

private theorem filterMap_congr_mem {α β : Type _} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
      rw [List.filterMap_cons, List.filterMap_cons, h x (List.mem_cons_self ..),
        filterMap_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem item_rename_subst (f : Nat → Nat) (μ : Nat → Term Symbol) (x : Item Symbol) :
    (x.rename f).subst μ = x.subst (fun y => μ (f y)) := by
  simp [Item.rename, Item.subst_comp]

namespace EnrichedObject

variable {ι : Type u} (X : EnrichedObject ι Symbol)

/-- The residual with a given substitution: the unlinked occurrences, by instance and then by
position, each with its value renamed by its instance and substituted, and its label kept. -/
def residualWith (δ : Interaction ι) (μ : Nat → Term Symbol) : LabelledClause Symbol :=
  (δ.unlinked X.values).filterMap fun o =>
    (X.labelledAt δ o).map (LabelledItem.instantiate fun y => μ (slot o.inst y))

/-- The *residual* of an interaction: its resolvent as values, with the labels of its unlinked
occurrences kept. In the paper this is the residual of a diagram (Definition
`def:enriched-execution`). For an interaction that is not solvable it is a placeholder, with
the identity substitution, as the resolvent is. -/
def residual [DecidableEq Symbol] (δ : Interaction ι) : LabelledClause Symbol :=
  X.residualWith δ ((δ.unifier X.values).getD Term.var)

variable {X}

theorem residualWith_values (δ : Interaction ι) (μ : Nat → Term Symbol) :
    (X.residualWith δ μ).values = δ.resolventWith X.values μ := by
  unfold residualWith Interaction.resolventWith LabelledClause.values
  rw [List.map_filterMap]
  congr 1
  funext o
  rw [item_values, Option.map_map, Option.map_map]
  congr 1
  funext l
  simp [Function.comp, item_rename_subst]

/-- The values of the residual are the resolvent. -/
theorem residual_values [DecidableEq Symbol] (δ : Interaction ι) :
    (X.residual δ).values = δ.resolvent X.values :=
  residualWith_values δ _

theorem labelledAt_mem {δ : Interaction ι} {o : Occurrence} {l : LabelledItem Symbol}
    (h : X.labelledAt δ o = some l) : ∃ i, l ∈ X.clauses i := by
  obtain ⟨i, -, hl⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨i, List.mem_of_getElem? hl⟩

/-- Each item of a residual is labelled by a label of the object. -/
theorem label_mem_of_mem_residualWith {δ : Interaction ι} {μ : Nat → Term Symbol}
    {l : LabelledItem Symbol} (h : l ∈ X.residualWith δ μ) :
    ∃ i, l.label ∈ X.labels i := by
  obtain ⟨o, -, hl⟩ := List.mem_filterMap.mp h
  obtain ⟨l₀, hl₀, rfl⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨i, hi⟩ := labelledAt_mem hl₀
  exact ⟨i, List.mem_map.mpr ⟨l₀, hi, rfl⟩⟩

theorem labelledAt_relabel {δ δ' : Interaction ι} (e : Interaction.Iso δ δ') {o : Occurrence}
    (ho : o.inst < δ.instances.length) :
    X.labelledAt δ' (o.relabel e.toFun) = X.labelledAt δ o := by
  simp only [labelledAt, Occurrence.relabel_inst, Occurrence.relabel_pos, e.label o.inst ho]

/-- Along an isomorphism, the residual of a solvable interaction is an instance of the residual
of the other. -/
theorem residual_instanceOf [DecidableEq Symbol] {δ δ' : Interaction ι}
    (e : Interaction.Iso δ δ') (h : δ'.Solvable X.values) :
    LabelledClause.InstanceOf (X.residual δ) (X.residual δ') := by
  obtain ⟨μ', hμ'⟩ := Interaction.solvable_iff_unifier.mp h
  obtain ⟨μ, hμ⟩ := Interaction.solvable_iff_unifier.mp (e.symm.solvable X.values h)
  obtain ⟨θ, hθ⟩ := (Interaction.unifier_principal hμ).2 _
    (e.solves_rename X.values (Interaction.unifier_principal hμ').1)
  refine ⟨θ, ?_⟩
  unfold residual
  rw [hμ, hμ', Option.getD_some, Option.getD_some]
  have key : (X.residualWith δ μ).instantiate θ =
      ((δ.unlinked X.values).map (Occurrence.relabel e.toFun)).filterMap fun o =>
        (X.labelledAt δ' o).map (LabelledItem.instantiate fun y => μ' (slot o.inst y)) := by
    unfold residualWith LabelledClause.instantiate
    rw [List.map_filterMap, List.filterMap_map]
    apply filterMap_congr_mem
    intro o ho
    have hlt := Interaction.inst_lt_of_mem_unlinked ho
    simp only [Function.comp, labelledAt_relabel e hlt, Option.map_map]
    congr 1
    funext l
    simp only [Function.comp, LabelledItem.instantiate_instantiate, Occurrence.relabel_inst]
    congr 1
    funext y
    have hθ' : ∀ x, μ' (renameSlots e.toFun x) = (μ x).subst θ := hθ
    rw [← hθ' (slot o.inst y), renameSlots_slot]
  rw [key]
  exact (e.unlinked_perm X.values).filterMap _

/-- **Residuals of isomorphic interactions.** Isomorphic solvable interactions have variant
residuals: the values are renamed jointly, the labels are the same, and the items are
permuted. This is the labelled form of `Interaction.Iso.resolvent_variant`. -/
theorem residual_variant [DecidableEq Symbol] {δ δ' : Interaction ι}
    (e : Interaction.Iso δ δ') (h : δ.Solvable X.values) :
    LabelledClause.Variant (X.residual δ) (X.residual δ') :=
  ⟨residual_instanceOf e (e.solvable X.values h), residual_instanceOf e.symm h⟩

end EnrichedObject

namespace EnrichedExecution

variable {ι : Type u} (X : EnrichedObject ι Symbol) (A : Symbol → Prop) [DecidableEq Symbol]

/-- The residual of a class: the residual of its representative. -/
noncomputable def residual (κ : EnrichedExecution X A) : LabelledClause Symbol :=
  X.residual (rep X A κ)

/-- The resolvent of a class: the resolvent of its representative over the values. -/
noncomputable def resolvent (κ : EnrichedExecution X A) : Clause Symbol :=
  (rep X A κ).resolvent X.values

theorem residual_values (κ : EnrichedExecution X A) :
    (residual X A κ).values = resolvent X A κ :=
  EnrichedObject.residual_values _

/-- An accepted interaction has a residual that is a variant of its class's. -/
theorem residual_mk (δ : Interaction ι) (h : X.Accepted A δ) :
    LabelledClause.Variant (X.residual δ) (residual X A (mk X A δ h)) :=
  (isomorphic_rep X A δ h).elim fun e => EnrichedObject.residual_variant e h.solvable

theorem resolvent_mk (δ : Interaction ι) (h : X.Accepted A δ) :
    Clause.Variant (δ.resolvent X.values) (resolvent X A (mk X A δ h)) := by
  rw [← EnrichedObject.residual_values, ← residual_values]
  exact (residual_mk X A δ h).values

end EnrichedExecution

/-! ## The embedding, union, hiding and modules -/

namespace EnrichedObject

variable {ι κ : Type u}

theorem ext {X Y : EnrichedObject ι Symbol} (hc : X.clauses = Y.clauses)
    (hs : X.extraObligations = Y.extraObligations) : X = Y := by
  cases X
  cases Y
  cases hc
  cases hs
  rfl

/-- The *embedding* `ι(P)` of a programme: each item labelled by itself, and no extra
obligation (Definition `def:enriched`, item 4). -/
def embed (P : ι → Clause Symbol) : EnrichedObject ι Symbol where
  clauses i := (P i).map LabelledItem.self
  extraObligations _ := False

theorem embed_values (P : ι → Clause Symbol) : (embed P).values = P := by
  funext i
  simp [values, embed, LabelledClause.values, Function.comp_def]

theorem embed_labels (P : ι → Clause Symbol) : (embed P).labels = P := by
  funext i
  simp [labels, embed, LabelledClause.labels, Function.comp_def]

/-- The obligations of `ι(P)` are the literals of `P`. -/
theorem obligation_embed {P : ι → Clause Symbol} {a : Literal Symbol} :
    (embed P).Obligation a ↔ ∃ i, Item.literal a ∈ P i := by
  unfold Obligation IsLabel
  rw [embed_labels]
  exact ⟨fun h => h.elim id fun h' => (h' : False).elim, Or.inl⟩

/-- The *union* of two enriched objects: the two families side by side, and the union of the
extra obligations (Definition `def:enriched`, item 4). -/
def union (X : EnrichedObject ι Symbol) (Y : EnrichedObject κ Symbol) :
    EnrichedObject (ι ⊕ κ) Symbol where
  clauses := Sum.elim X.clauses Y.clauses
  extraObligations a := X.extraObligations a ∨ Y.extraObligations a

variable {X : EnrichedObject ι Symbol} {Y : EnrichedObject κ Symbol}

theorem union_values : (X.union Y).values = Sum.elim X.values Y.values := by
  funext s
  cases s <;> rfl

theorem union_labels : (X.union Y).labels = Sum.elim X.labels Y.labels := by
  funext s
  cases s <;> rfl

theorem isLabel_union {a : Literal Symbol} :
    (X.union Y).IsLabel a ↔ X.IsLabel a ∨ Y.IsLabel a := by
  simp only [IsLabel, union_labels]
  constructor
  · rintro ⟨s, hs⟩
    cases s with
    | inl i => exact Or.inl ⟨i, hs⟩
    | inr j => exact Or.inr ⟨j, hs⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨.inl i, hi⟩
    · exact ⟨.inr j, hj⟩

/-- The obligations of a union are those of its two sides. -/
theorem obligation_union {a : Literal Symbol} :
    (X.union Y).Obligation a ↔ X.Obligation a ∨ Y.Obligation a := by
  unfold Obligation
  rw [isLabel_union]
  show (X.IsLabel a ∨ Y.IsLabel a) ∨ (X.extraObligations a ∨ Y.extraObligations a) ↔ _
  constructor
  · rintro ((h | h) | (h | h))
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  · rintro ((h | h) | (h | h))
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

/-- The embedding commutes with union: `ι(P ⊎ Q) = ι(P) ⊎ ι(Q)`. -/
theorem embed_union (P : ι → Clause Symbol) (Q : κ → Clause Symbol) :
    embed (Sum.elim P Q) = (embed P).union (embed Q) := by
  apply ext
  · funext s
    cases s <;> rfl
  · funext a
    simp [embed, union]

/-- **Hiding** the symbols `A` (Definition `def:hiding`, item 1): one labelled clause for each
class of the execution on `A`, the residual of its representative, and as extra obligations
all the obligations of the object. Labels are kept and values updated, so the obligations do
not change (`obligation_hide`). -/
noncomputable def hide [DecidableEq Symbol] (X : EnrichedObject ι Symbol) (A : Symbol → Prop) :
    EnrichedObject (EnrichedExecution X A) Symbol where
  clauses := EnrichedExecution.residual X A
  extraObligations := X.Obligation

/-- The labels of a hiding are labels of the object. -/
theorem isLabel_of_isLabel_hide [DecidableEq Symbol] {A : Symbol → Prop} {a : Literal Symbol}
    (h : (X.hide A).IsLabel a) : X.IsLabel a := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨l, hl, hla⟩ := List.mem_map.mp hc
  obtain ⟨i, hi⟩ := label_mem_of_mem_residualWith hl
  exact ⟨i, hla ▸ hi⟩

/-- Hiding keeps the obligations: `O(Hide_A(X)) = O(X)`. -/
theorem obligation_hide [DecidableEq Symbol] {A : Symbol → Prop} {a : Literal Symbol} :
    (X.hide A).Obligation a ↔ X.Obligation a :=
  ⟨fun h => h.elim (fun h => Or.inl (isLabel_of_isLabel_hide h)) id, Or.inr⟩

/-- The *enriched execution* `Exh_P(Ψ)` of a module `Ψ` with private symbols `P` (Definition
`def:hiding`, item 2): one labelled clause for each class of `Ψ` on `P` under structural
maximality, its resolvent with the items of `Ψ` at its unlinked occurrences as labels; and as
extra obligations the literals of `Ψ` whose symbol is public, whether or not their clauses lie
in a class. -/
noncomputable def ofModule [DecidableEq Symbol] (Ψ : ι → Clause Symbol) (P : Symbol → Prop) :
    EnrichedObject (Execution Ψ P .maximal) Symbol where
  clauses c := (embed Ψ).residual (Execution.rep Ψ P .maximal c)
  extraObligations a := ¬ P a.symbol ∧ ∃ i, Item.literal a ∈ Ψ i

/-! ## Admissible contexts and the readings -/

/-- An enriched object *avoids* the symbols `P` when no obligation has its symbol in `P`: no
label and no extra obligation. Its values then have none either
(`Avoids.not_mem_values`). An *admissible context* for the private symbols `P` is an
enriched object that avoids `P` (Definition `def:ctx-equiv`, item 1). -/
def Avoids (W : EnrichedObject κ Symbol) (P : Symbol → Prop) : Prop :=
  ∀ a, W.Obligation a → ¬ P a.symbol

theorem Avoids.not_mem_values {W : EnrichedObject κ Symbol} {P : Symbol → Prop}
    (h : W.Avoids P) {j : κ} {a : Literal Symbol} (ha : Item.literal a ∈ W.values j) :
    ¬ P a.symbol := by
  obtain ⟨l, hl, hv⟩ := List.mem_map.mp ha
  obtain ⟨b, σ, hb, rfl⟩ := LabelledItem.label_of_value hv
  exact h b (Or.inl ⟨j, List.mem_map.mpr ⟨l, hl, hb⟩⟩)

theorem Avoids.union {X : EnrichedObject ι Symbol} {W : EnrichedObject κ Symbol}
    {P : Symbol → Prop} (hX : X.Avoids P) (hW : W.Avoids P) : (X.union W).Avoids P :=
  fun a ha => (obligation_union.mp ha).elim (hX a) (hW a)

theorem Avoids.mono {W : EnrichedObject κ Symbol} {P Q : Symbol → Prop} (h : W.Avoids P)
    (hQ : ∀ s, Q s → P s) : W.Avoids Q :=
  fun a ha hq => h a ha (hQ _ hq)

/-- Two enriched objects are *isomorphic* when a bijection of their indices carries each
labelled clause to a variant, and their extra obligations are equal. This is the paper's
`X ≈ Y` (Definition `def:ctx-equiv`, item 3) with equal extra obligations, where the paper
allows them to differ by inert literals, and with labels kept rather than renamed. -/
def Isomorphic (X : EnrichedObject ι Symbol) (Y : EnrichedObject κ Symbol) : Prop :=
  ∃ f : ι → κ, Function.Injective f ∧ Function.Surjective f ∧
    (∀ i, LabelledClause.Variant (X.clauses i) (Y.clauses (f i))) ∧
    ∀ a, X.extraObligations a ↔ Y.extraObligations a

end EnrichedObject

/-- The classes of an execution whose resolvent is a variant of `η`. -/
def EnrichedExecution.WithResolvent {ι : Type u} [DecidableEq Symbol] (X : EnrichedObject ι Symbol)
    (A : Symbol → Prop) (η : Clause Symbol) : Type u :=
  {c : EnrichedExecution X A // Clause.Variant (EnrichedExecution.resolvent X A c) η}

namespace EnrichedObject

variable {ι κ ι' : Type u} [DecidableEq Symbol]

/-- Two executions have the *same resolvents* (the paper's `≃_E`, equality of entries): each
class of one has a class of the other whose resolvent is a variant of its own. -/
def ResolventsAgree (X : EnrichedObject ι Symbol) (A : Symbol → Prop) (Y : EnrichedObject κ Symbol)
    (B : Symbol → Prop) : Prop :=
  (∀ c : EnrichedExecution X A, ∃ c' : EnrichedExecution Y B,
    Clause.Variant (EnrichedExecution.resolvent X A c) (EnrichedExecution.resolvent Y B c')) ∧
  (∀ c' : EnrichedExecution Y B, ∃ c : EnrichedExecution X A,
    Clause.Variant (EnrichedExecution.resolvent X A c) (EnrichedExecution.resolvent Y B c'))

/-- Two executions have the *same counts* (the paper's `≃_#`): for every clause `η`, the
classes whose resolvent is a variant of `η` are in bijection. This covers infinite counts. -/
def CountsAgree (X : EnrichedObject ι Symbol) (A : Symbol → Prop) (Y : EnrichedObject κ Symbol)
    (B : Symbol → Prop) : Prop :=
  ∀ η : Clause Symbol, ∃ f : EnrichedExecution.WithResolvent X A η → EnrichedExecution.WithResolvent Y B η,
    Function.Injective f ∧ Function.Surjective f

theorem ResolventsAgree.refl (X : EnrichedObject ι Symbol) (A : Symbol → Prop) :
    ResolventsAgree X A X A :=
  ⟨fun c => ⟨c, Clause.Variant.refl _⟩, fun c => ⟨c, Clause.Variant.refl _⟩⟩

theorem ResolventsAgree.symm {X : EnrichedObject ι Symbol} {A : Symbol → Prop}
    {Y : EnrichedObject κ Symbol} {B : Symbol → Prop} (h : ResolventsAgree X A Y B) :
    ResolventsAgree Y B X A :=
  ⟨fun c' => (h.2 c').elim fun c hc => ⟨c, hc.symm⟩,
    fun c => (h.1 c).elim fun c' hc => ⟨c', hc.symm⟩⟩

theorem ResolventsAgree.trans {X : EnrichedObject ι Symbol} {A : Symbol → Prop}
    {Y : EnrichedObject κ Symbol} {B : Symbol → Prop} {Z : EnrichedObject ι' Symbol}
    {C : Symbol → Prop} (h : ResolventsAgree X A Y B) (h' : ResolventsAgree Y B Z C) :
    ResolventsAgree X A Z C := by
  refine ⟨fun c => ?_, fun c'' => ?_⟩
  · obtain ⟨c', hc⟩ := h.1 c
    obtain ⟨c'', hc'⟩ := h'.1 c'
    exact ⟨c'', hc.trans hc'⟩
  · obtain ⟨c', hc'⟩ := h'.2 c''
    obtain ⟨c, hc⟩ := h.2 c'
    exact ⟨c, hc.trans hc'⟩

/-- Same counts give the same resolvents. -/
theorem ResolventsAgree.of_countsAgree {X : EnrichedObject ι Symbol} {A : Symbol → Prop}
    {Y : EnrichedObject κ Symbol} {B : Symbol → Prop} (h : CountsAgree X A Y B) :
    ResolventsAgree X A Y B := by
  refine ⟨fun c => ?_, fun c' => ?_⟩
  · obtain ⟨f, -, -⟩ := h (EnrichedExecution.resolvent X A c)
    exact ⟨(f ⟨c, Clause.Variant.refl _⟩).1, (f ⟨c, Clause.Variant.refl _⟩).2.symm⟩
  · obtain ⟨f, -, hf⟩ := h (EnrichedExecution.resolvent Y B c')
    obtain ⟨c, hc⟩ := hf ⟨c', Clause.Variant.refl _⟩
    exact ⟨c.1, by rw [hc] at *; exact c.2⟩

/-- `X ≡E Y` for the private symbols `P` (Definition `def:ctx-equiv`, item 2): against every
admissible context `W`, with all symbols selected in the final execution, the unions `W ⊎ X`
and `W ⊎ Y` have the same resolvents. The paper writes `X ⊎ W`; the context comes first here,
as in the staged programmes of `Staging/Staging.lean`. -/
def ContextEquivE (P : Symbol → Prop) (X : EnrichedObject ι Symbol)
    (Y : EnrichedObject ι' Symbol) : Prop :=
  ∀ (κ : Type u) (W : EnrichedObject κ Symbol), W.Avoids P →
    ResolventsAgree (W.union X) (fun _ => True) (W.union Y) (fun _ => True)

/-- `X ≡N Y` for the private symbols `P` (Definition `def:ctx-equiv`, item 2): against every
admissible context `W`, with all symbols selected, the unions `W ⊎ X` and `W ⊎ Y` have the same
counts. -/
def ContextEquivN (P : Symbol → Prop) (X : EnrichedObject ι Symbol)
    (Y : EnrichedObject ι' Symbol) : Prop :=
  ∀ (κ : Type u) (W : EnrichedObject κ Symbol), W.Avoids P →
    CountsAgree (W.union X) (fun _ => True) (W.union Y) (fun _ => True)

theorem ContextEquivN.contextEquivE {P : Symbol → Prop} {X : EnrichedObject ι Symbol}
    {Y : EnrichedObject ι' Symbol} (h : ContextEquivN P X Y) : ContextEquivE P X Y :=
  fun κ W hW => ResolventsAgree.of_countsAgree (h κ W hW)

end EnrichedObject

end TranscendentalSyntax
