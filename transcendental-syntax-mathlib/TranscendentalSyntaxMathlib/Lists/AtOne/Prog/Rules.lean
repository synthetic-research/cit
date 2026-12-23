import TranscendentalSyntaxMathlib.ExecutionRules.Rules
import TranscendentalSyntaxMathlib.Lists.AtOne.Identity
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Symbols

/-!
# Series at 1 satisfy the rules of execution

Paper III (Logic) at main bf83d994, Section 2: Definition 2.5 (LOG-005, series at 1 and their
execution), Lemma 2.6 (LOG-006, the three rules) with the paragraph on relabelling after it, and
the steps *Composition* and *Identities* of the proof of Theorem 2.8 (LOG-008). This module makes
the series at 1 of `TranscendentalSyntaxMathlib/Lists/AtOne/` an instance of the class
`Contraction.Logic.ExecutionRules` (`TranscendentalSyntaxMathlib/ExecutionRules/Rules.lean`).

**Heads and terms apart.** The class is a family `Series α`, one for each type `α` of the
symbols of literals, with relabelling along injections `α ↪ β` that moves the symbols of
literals only: Paper III's relabelling leaves "terms, and the symbols inside them" alone. The
core's literals use one type of symbols for both. So the instance takes a type `Γ` of term
symbols, fixed, and the *sorted* series over `α ⊕ Γ` (`SortedSeries Γ α`): the series at 1 whose
clauses have the symbols of their literals in `α` (`Sum.inl`) and every symbol inside a term in
`Γ` (`Sum.inr`) (`Configuration.Sorted`). Relabelling along `f : α → β` maps the heads along `f`
and leaves terms alone (`SortedSeries.mapHeads`, along any map; configurations that become equal
add their weights). With `Γ` Paper III's set of symbols, the sorted series over `Γ ⊕ Γ` are
Paper III's own series (`sortSeries`, in `TranscendentalSyntaxMathlib/Lists/AtOne/Prog/Calculus.lean`).

**The rules.** Each axiom of the class comes from a theorem of the package:
* the sum and `0` of series at 1, an additive submonoid (`sortedSubmonoid`);
* support: `Series.heads_execution`, `Series.execution_noLiteralOn`;
* staging (X2): `Series.execution_empty`, `Series.execution_staging`;
* independent parts (X3): `Series.execution_independent`;
* relabelling: `Series.execution_mapSymbols`, for injective maps between types of symbols;
* the identity law: `Series.execution_add_wires`, the general identity law of the package, read
  along the copy `(X ⊕ T) ⊕ T` of the class;
* restriction (`exists_relabel`): a sorted series whose literals have their symbols in the range
  of an injection is a relabelling along it, because terms do not move (`Clause.exists_preimage`).

Execution keeps sorted series sorted (`Series.sorted_execution`): the residual of an accepted
interaction keeps the items of its unlinked occurrences, renamed, under its principal unifier,
which takes its symbols from the arguments of the linked literals (`within_of_principal`); and a
class of nonzero weight has only instances of nonzero weight, which are sorted.

Core declarations used: `Term`, `Literal`, `Item`, `Clause`, `Sign`, `Sign.flip`,
`Interaction.item_eq_some`, `Interaction.literal_eq_some`, `Interaction.argument`,
`Interaction.equations`, `Interaction.unifier`, `Interaction.unifier_principal`,
`Interaction.resolventWith`, `Interaction.resolvent`. Package declarations used:
`Contraction.Logic.ExecutionRules`, `Contraction.Logic.signedWire`, `Configuration`,
`Configuration.heads`, `Configuration.relabel`, `Configuration.free_iff_heads`, `Series`,
`Series.NoLiteralOn`, `Series.single`, `Series.single_apply_ne_zero_iff`, `Series.wires`,
`Series.execution`, `Series.execution_add_wires`, `Series.execution_staging`,
`Series.execution_independent`, `Series.execution_empty`, `Series.heads_execution`,
`Series.execution_noLiteralOn`, `Programme.residual`, `Programme.classWeight`,
`Programme.weight_ne_zero_of_mem`, `wire`, `mk_eq_mk_of_perm`, and from
`TranscendentalSyntaxMathlib/Lists/AtOne/Prog/Symbols.lean` `Term.Within`,
`Configuration.mapSymbols`, `Series.pushforward`, `Series.execution_mapSymbols`,
`within_of_principal`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification
open scoped ENNReal

universe u v

/-! ## Sorted items and lists -/

section Sorted

variable {S : Type u} {S' : Type v}

theorem Term.within_rename_iff {p : S → Prop} {g : ℕ → ℕ} {t : Term S} :
    Term.Within p (t.subst fun x => .var (g x)) ↔ Term.Within p t :=
  ⟨Term.Within.of_subst, fun h => h.subst fun _ => trivial⟩

theorem Term.within_mapSymbols_iff {f : S → S'} {p : S → Prop} {q : S' → Prop}
    (h : ∀ c, q (f c) ↔ p c) {t : Term S} :
    Term.Within q (Term.mapSymbols f t) ↔ Term.Within p t :=
  ⟨fun ht => ht.of_mapSymbols.mono fun c hc => (h c).1 hc,
    fun ht => Term.Within.mapSymbols (ht.mono fun c hc => (h c).2 hc)⟩

/-- Two maps that agree on the symbols of a term map it alike. -/
theorem Term.mapSymbols_congr {f f' : S → S'} {t : Term S}
    (h : Term.Within (fun c => f c = f' c) t) : Term.mapSymbols f t = Term.mapSymbols f' t := by
  induction t with
  | var x => rfl
  | symbol a => exact congrArg Term.symbol h
  | pair t t' h₁ h₂ => simp [h₁ h.1, h₂ h.2]

variable {α β : Type u} {Γ : Type u}

/-- An item over `α ⊕ Γ` is *sorted* when the symbol of a literal is a head symbol, in `α`, and
every symbol inside a term is a term symbol, in `Γ`. -/
def Item.Sorted : Item (α ⊕ Γ) → Prop
  | .term t => Term.Within (· ∈ Set.range Sum.inr) t
  | .literal a => a.symbol ∈ Set.range Sum.inl ∧ Term.Within (· ∈ Set.range Sum.inr) a.arg

theorem Item.sorted_rename_iff {x : Item (α ⊕ Γ)} {g : ℕ → ℕ} :
    Item.Sorted (x.rename g) ↔ Item.Sorted x := by
  cases x with
  | term t => exact Term.within_rename_iff
  | literal a => exact and_congr Iff.rfl Term.within_rename_iff

theorem Item.Sorted.subst {x : Item (α ⊕ Γ)} (hx : Item.Sorted x) {μ : ℕ → Term (α ⊕ Γ)}
    (hμ : ∀ y, Term.Within (· ∈ Set.range Sum.inr) (μ y)) : Item.Sorted (x.subst μ) := by
  cases x with
  | term t => exact Term.Within.subst hx hμ
  | literal a => exact ⟨hx.1, Term.Within.subst hx.2 hμ⟩

theorem sum_map_mem_range_inl_iff (f : α → β) (c : α ⊕ Γ) :
    Sum.map f id c ∈ Set.range (Sum.inl : β → β ⊕ Γ) ↔ c ∈ Set.range (Sum.inl : α → α ⊕ Γ) := by
  rcases c with a | g <;> simp

theorem sum_map_mem_range_inr_iff (f : α → β) (c : α ⊕ Γ) :
    Sum.map f id c ∈ Set.range (Sum.inr : Γ → β ⊕ Γ) ↔ c ∈ Set.range (Sum.inr : Γ → α ⊕ Γ) := by
  rcases c with a | g <;> simp

/-- Relabelling heads along any map keeps and reflects sortedness. -/
theorem Item.sorted_mapSymbols_iff (f : α → β) (x : Item (α ⊕ Γ)) :
    Item.Sorted (Item.mapSymbols (Sum.map f id) (Sum.map f id) x) ↔ Item.Sorted x := by
  cases x with
  | term t => exact Term.within_mapSymbols_iff (sum_map_mem_range_inr_iff f)
  | literal a =>
    exact and_congr (sum_map_mem_range_inl_iff f a.symbol)
      (Term.within_mapSymbols_iff (sum_map_mem_range_inr_iff f))

/-- On a sorted item, maps of symbols matter only on heads for literals and on term symbols for
terms. -/
theorem Item.mapSymbols_congr {φ φ' ψ ψ' : α ⊕ Γ → S'} {x : Item (α ⊕ Γ)} (hx : Item.Sorted x)
    (hφ : ∀ a, φ (Sum.inl a) = φ' (Sum.inl a)) (hψ : ∀ g, ψ (Sum.inr g) = ψ' (Sum.inr g)) :
    Item.mapSymbols φ ψ x = Item.mapSymbols φ' ψ' x := by
  have ht : ∀ {t : Term (α ⊕ Γ)}, Term.Within (· ∈ Set.range Sum.inr) t →
      Term.mapSymbols ψ t = Term.mapSymbols ψ' t := fun ht =>
    Term.mapSymbols_congr (ht.mono fun c ⟨g, hg⟩ => hg ▸ hψ g)
  cases x with
  | term t => exact congrArg Item.term (ht hx)
  | literal a =>
    obtain ⟨⟨b, hb⟩, ha⟩ := hx
    show Item.literal ⟨a.sign, φ a.symbol, Term.mapSymbols ψ a.arg⟩ =
      Item.literal ⟨a.sign, φ' a.symbol, Term.mapSymbols ψ' a.arg⟩
    rw [← hb, hφ b, ht ha]

/-- A list is *sorted* when its items are. -/
def Clause.Sorted (L : Clause (α ⊕ Γ)) : Prop :=
  ∀ x ∈ L, Item.Sorted x

theorem Clause.Sorted.of_variant {L L' : Clause (α ⊕ Γ)} (h : Variant L L')
    (hL : Clause.Sorted L) : Clause.Sorted L' := by
  obtain ⟨σ, hσ⟩ := h
  intro x hx
  obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 (hσ.symm.subset hx)
  exact Item.sorted_rename_iff.2 (hL x₀ hx₀)

/-- **Preimages along an injection of heads**: a sorted list whose literals have their symbols in
the range of an injection `f` is the image of a list. -/
theorem Clause.exists_preimage {f : α → β} (hf : Function.Injective f) {L : Clause (β ⊕ Γ)}
    (hL : Clause.Sorted L)
    (hh : ∀ a : Literal (β ⊕ Γ), Item.literal a ∈ L → ∃ b, a.symbol = Sum.inl (f b)) :
    ∃ L₀, Clause.mapSymbols (Sum.map f id) (Sum.map f id) L₀ = L := by
  have hF : Function.Injective (Sum.map f (id : Γ → Γ)) := hf.sumMap Function.injective_id
  have hterm : ∀ {t : Term (β ⊕ Γ)}, Term.Within (· ∈ Set.range Sum.inr) t →
      Term.mapSymbols (Sum.map f id) (Term.pull (Sum.map f id) t) = t := fun ht =>
    Term.mapSymbols_pull hF (ht.mono fun c ⟨g, hg⟩ => ⟨Sum.inr g, hg⟩)
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons x L ih =>
    obtain ⟨L₀, hL₀⟩ := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
      fun a ha => hh a (List.mem_cons_of_mem _ ha)
    have hx := hL x List.mem_cons_self
    cases x with
    | term t =>
      exact ⟨.term (Term.pull (Sum.map f id) t) :: L₀, by
        rw [Clause.mapSymbols, List.map_cons, ← Clause.mapSymbols, hL₀]
        exact congrArg (· :: L) (congrArg Item.term (hterm hx))⟩
    | literal a =>
      obtain ⟨b, hb⟩ := hh a List.mem_cons_self
      exact ⟨.literal ⟨a.sign, Sum.inl b, Term.pull (Sum.map f id) a.arg⟩ :: L₀, by
        rw [Clause.mapSymbols, List.map_cons, ← Clause.mapSymbols, hL₀]
        refine congrArg (· :: L) ?_
        show Item.literal ⟨a.sign, Sum.inl (f b), _⟩ = _
        rw [hterm hx.2, ← hb]⟩

end Sorted

end Contraction.AtOne

namespace Contraction

open TranscendentalSyntax AtOne

universe u

section Sorted

variable {α β : Type u} {Γ : Type u}

/-- A configuration over `α ⊕ Γ` is *sorted* when its lists are: the symbols of its literals are
in `α`, the symbols inside its terms in `Γ`. -/
def Configuration.Sorted (E : Configuration (α ⊕ Γ)) : Prop :=
  Quotient.liftOn E Clause.Sorted fun _ _ h =>
    propext ⟨Clause.Sorted.of_variant h, Clause.Sorted.of_variant (Variant.symm h)⟩

@[simp] theorem Configuration.sorted_mk (L : Clause (α ⊕ Γ)) :
    (Configuration.mk L).Sorted ↔ Clause.Sorted L :=
  Iff.rfl

theorem Configuration.sorted_out {E : Configuration (α ⊕ Γ)} (hE : E.Sorted) :
    Clause.Sorted (Configuration.out E) := by
  rw [← Configuration.mk_out E] at hE
  exact hE

theorem Configuration.sorted_mapSymbols_iff (f : α → β) (E : Configuration (α ⊕ Γ)) :
    (E.mapSymbols (Sum.map f id) (Sum.map f id)).Sorted ↔ E.Sorted := by
  obtain ⟨L, rfl⟩ := Configuration.mk_surjective E
  rw [Configuration.mapSymbols_mk, Configuration.sorted_mk, Configuration.sorted_mk]
  simp only [Clause.Sorted, Clause.mapSymbols, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Item.sorted_mapSymbols_iff]

/-- The heads of a sorted configuration are head symbols. -/
theorem Configuration.Sorted.head_mem {E : Configuration (α ⊕ Γ)} (hE : E.Sorted)
    {p : Sign × (α ⊕ Γ)} (hp : p ∈ E.heads) : p.2 ∈ Set.range Sum.inl := by
  obtain ⟨L, rfl⟩ := Configuration.mk_surjective E
  obtain ⟨x, hx, hp⟩ := hp
  cases x with
  | term t => cases hp
  | literal a =>
    cases hp
    exact (hE _ hx).1

/-- On a sorted configuration, maps of symbols matter only on heads for literals and on term
symbols for terms. -/
theorem Configuration.mapSymbols_congr {S' : Type u} {φ φ' ψ ψ' : α ⊕ Γ → S'}
    {E : Configuration (α ⊕ Γ)} (hE : E.Sorted) (hφ : ∀ a, φ (Sum.inl a) = φ' (Sum.inl a))
    (hψ : ∀ g, ψ (Sum.inr g) = ψ' (Sum.inr g)) : E.mapSymbols φ ψ = E.mapSymbols φ' ψ' := by
  obtain ⟨L, rfl⟩ := Configuration.mk_surjective E
  rw [Configuration.mapSymbols_mk, Configuration.mapSymbols_mk]
  exact congrArg Configuration.mk
    (List.map_congr_left fun x hx => Item.mapSymbols_congr (hE x hx) hφ hψ)

end Sorted

end Contraction

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification
open scoped ENNReal

universe u v

/-! ## Execution keeps sorted series sorted -/

section Execution

variable {α Γ : Type u} {ι : Type v}

/-- The arguments of the literals of an interaction over sorted lists are within the term
symbols. -/
theorem argument_within {P : ι → Clause (α ⊕ Γ)} {δ : TranscendentalSyntax.Interaction ι}
    (hP : ∀ i ∈ δ.instances, Clause.Sorted (P i)) {o : Occurrence} {t : Term (α ⊕ Γ)}
    (h : δ.argument P o = some t) : Term.Within (· ∈ Set.range Sum.inr) t := by
  unfold TranscendentalSyntax.Interaction.argument at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨i, hi, hk⟩ := TranscendentalSyntax.Interaction.item_eq_some.1
    (TranscendentalSyntax.Interaction.literal_eq_some.1 ha)
  exact Term.within_rename_iff.2 (hP i (List.mem_of_getElem? hi) _ (List.mem_of_getElem? hk)).2

/-- The equations of an interaction over sorted lists are within the term symbols. -/
theorem equations_within {P : ι → Clause (α ⊕ Γ)} {δ : TranscendentalSyntax.Interaction ι}
    (hP : ∀ i ∈ δ.instances, Clause.Sorted (P i)) :
    ∀ e ∈ δ.equations P, Term.Within (· ∈ Set.range Sum.inr) e.1 ∧
      Term.Within (· ∈ Set.range Sum.inr) e.2 := by
  intro e he
  unfold TranscendentalSyntax.Interaction.equations at he
  obtain ⟨l, -, hl⟩ := List.mem_filterMap.1 he
  cases h1 : δ.argument P l.1 with
  | none => simp [h1] at hl
  | some s =>
    cases h2 : δ.argument P l.2 with
    | none => simp [h1, h2] at hl
    | some t =>
      simp only [h1, h2, Option.some.injEq] at hl
      subst hl
      exact ⟨argument_within hP h1, argument_within hP h2⟩

/-- **The resolvent of an interaction over sorted lists is sorted**: its items are the unlinked
items, renamed, under the principal unifier, whose values take their symbols from the equations
(`within_of_principal`). -/
theorem resolvent_sorted [DecidableEq (α ⊕ Γ)] {P : ι → Clause (α ⊕ Γ)}
    {δ : TranscendentalSyntax.Interaction ι} (hP : ∀ i ∈ δ.instances, Clause.Sorted (P i)) :
    Clause.Sorted (δ.resolvent P) := by
  have hμ : ∀ x, Term.Within (· ∈ Set.range Sum.inr) (((δ.unifier P).getD Term.var) x) := by
    cases h : δ.unifier P with
    | none => exact fun _ => trivial
    | some μ =>
      exact within_of_principal (TranscendentalSyntax.Interaction.unifier_principal h)
        (equations_within hP)
  intro y hy
  unfold TranscendentalSyntax.Interaction.resolvent
    TranscendentalSyntax.Interaction.resolventWith at hy
  obtain ⟨o, -, hx⟩ := List.mem_filterMap.1 hy
  cases hxo : δ.item P o with
  | none => simp [hxo] at hx
  | some x =>
    rw [hxo, Option.map_some, Option.some_inj] at hx
    subst hx
    obtain ⟨i, hi, hk⟩ := TranscendentalSyntax.Interaction.item_eq_some.1 hxo
    exact (Item.sorted_rename_iff.2
      (hP i (List.mem_of_getElem? hi) x (List.mem_of_getElem? hk))).subst hμ

/-- **Execution keeps sorted series sorted**: a configuration of nonzero weight in `σ_R` is the
residual of a class whose instances have nonzero weight, hence are sorted lists. -/
theorem Series.sorted_execution [DecidableEq (α ⊕ Γ)] {σ : Series (α ⊕ Γ)}
    (hσ : ∀ E, σ E ≠ 0 → E.Sorted) (R : Set (α ⊕ Γ)) {D : Configuration (α ⊕ Γ)}
    (hD : σ.execution R D ≠ 0) : D.Sorted := by
  obtain ⟨κ, hκ⟩ : ∃ κ : {κ // σ.programme.residual R κ = D},
      σ.programme.classWeight R κ ≠ 0 := by
    by_contra h
    exact hD (tsum_eq_zero_iff.2 fun κ => by
      by_contra hκ
      exact h ⟨κ, hκ⟩)
  rw [← κ.2, AtOne.Programme.residual, Configuration.sorted_mk]
  exact resolvent_sorted fun i hi =>
    Configuration.sorted_out (hσ i (Programme.weight_ne_zero_of_mem hκ hi))

/-- The image of a series with one clause has one clause, the image, with the same weight. -/
theorem Series.pushforward_single {S S' : Type u} (F : Configuration S → Configuration S')
    (E : Configuration S) (w : ℝ≥0∞) :
    (Series.single E w).pushforward F = Series.single (F E) w := by
  funext D
  by_cases hD : F E = D
  · subst hD
    rw [Series.pushforward_apply, tsum_eq_single (⟨E, rfl⟩ : {E' // F E' = F E}) fun E' hE' => ?_]
    · simp [Series.single]
    · have h : E'.1 ≠ E := fun h => hE' (Subtype.ext h)
      simp [Series.single, h]
  · rw [Series.pushforward_apply_eq_zero fun E' hE' => ?_]
    · simp [Series.single, Ne.symm hD]
    · have h : E' ≠ E := fun h => hD (h ▸ hE')
      simp [Series.single, h]

end Execution

/-- A finite sum of series of one configuration of weight `1`, at `E`, counts the indices whose
configuration is `E`. -/
theorem Series.sum_single_apply {S : Type u} {T : Type*} [Fintype T] (W : T → Configuration S)
    (E : Configuration S) :
    ∑ t, Series.single (W t) 1 E = ∑' _ : {t : T // W t = E}, (1 : ℝ≥0∞) := by
  classical
  rw [show (∑' _ : {t : T // W t = E}, (1 : ℝ≥0∞)) =
      ∑' t, ({t | W t = E} : Set T).indicator (fun _ => 1) t from
    tsum_subtype {t | W t = E} (fun _ => (1 : ℝ≥0∞)), tsum_fintype]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : W t = E
  · simp [Series.single, Set.indicator, h]
  · simp [Series.single, Set.indicator, h, Ne.symm h]

/-! ## Sorted series -/

variable (Γ : Type u) in
/-- The sorted series at 1 over `α ⊕ Γ`: closed under sums, with `0`. -/
def sortedSubmonoid (α : Type u) : AddSubmonoid (Series (α ⊕ Γ)) where
  carrier := {σ | ∀ E, σ E ≠ 0 → E.Sorted}
  add_mem' := by
    intro σ τ hσ hτ E hE
    by_cases h : σ E = 0
    · refine hτ E fun h' => hE ?_
      show σ E + τ E = 0
      rw [h, h', add_zero]
    · exact hσ E h
  zero_mem' := fun _ hE => (hE rfl).elim

/-- **Sorted series** over `α`, with the term symbols `Γ`: the series at 1 over `α ⊕ Γ` whose
clauses have the symbols of their literals in `α` and the symbols inside their terms in `Γ`. -/
abbrev SortedSeries (Γ α : Type u) : Type u := sortedSubmonoid Γ α

theorem mem_sortedSubmonoid {Γ α : Type u} {σ : Series (α ⊕ Γ)} :
    σ ∈ sortedSubmonoid Γ α ↔ ∀ E, σ E ≠ 0 → E.Sorted :=
  Iff.rfl

namespace SortedSeries

variable {Γ α β γ : Type u}

theorem sorted (σ : SortedSeries Γ α) {E : Configuration (α ⊕ Γ)} (hE : σ.1 E ≠ 0) : E.Sorted :=
  mem_sortedSubmonoid.1 σ.2 E hE

/-! ### Literals -/

/-- A sorted series *has a literal* with the symbol `a` and the sign `s` when one of its clauses
has the head `(s, a)`. -/
def HasLiteral (σ : SortedSeries Γ α) (a : α) (s : Sign) : Prop :=
  ∃ E, σ.1 E ≠ 0 ∧ (s, Sum.inl a) ∈ E.heads

theorem not_hasLiteral_zero (a : α) (s : Sign) : ¬HasLiteral (0 : SortedSeries Γ α) a s :=
  fun ⟨_, hE, _⟩ => hE rfl

theorem hasLiteral_add {σ τ : SortedSeries Γ α} {a : α} {s : Sign}
    (h : HasLiteral (σ + τ) a s) : HasLiteral σ a s ∨ HasLiteral τ a s := by
  obtain ⟨E, hE, hp⟩ := h
  by_cases hσ : σ.1 E = 0
  · refine Or.inr ⟨E, fun hτ => hE ?_, hp⟩
    show σ.1 E + τ.1 E = 0
    rw [hσ, hτ, add_zero]
  · exact Or.inl ⟨E, hσ, hp⟩

/-- No literal on `R`, read on the series at 1 over `α ⊕ Γ`. -/
theorem noLiteralOn_of {σ : SortedSeries Γ α} {R : Set α}
    (h : ∀ a ∈ R, ∀ s, ¬HasLiteral σ a s) : σ.1.NoLiteralOn (Sum.inl '' R) := by
  intro E hE
  rw [Configuration.free_iff_heads]
  rintro ⟨s, c⟩ hp ⟨a, ha, rfl⟩
  exact h a ha s ⟨E, hE, hp⟩

/-! ### Relabelling heads -/

/-- **Relabelling** a sorted series along a map `f` of the symbols of literals: the heads move
along `f`, terms are left alone; configurations with one image add their weights. -/
noncomputable def mapHeads (f : α → β) : SortedSeries Γ α →+ SortedSeries Γ β where
  toFun σ := ⟨σ.1.pushforward (Configuration.mapSymbols (Sum.map f id) (Sum.map f id)),
    mem_sortedSubmonoid.2 fun D hD => by
      obtain ⟨E, rfl, hE⟩ := Series.exists_of_pushforward_ne_zero hD
      exact (Configuration.sorted_mapSymbols_iff f E).2 (σ.sorted hE)⟩
  map_zero' := Subtype.ext (Series.pushforward_zero _)
  map_add' σ τ := Subtype.ext (Series.pushforward_add _ σ.1 τ.1)

theorem mapHeads_val (f : α → β) (σ : SortedSeries Γ α) :
    (mapHeads f σ).1 = σ.1.pushforward (Configuration.mapSymbols (Sum.map f id) (Sum.map f id)) :=
  rfl

theorem mapHeads_id (σ : SortedSeries Γ α) : mapHeads id σ = σ := by
  apply Subtype.ext
  rw [mapHeads_val, Sum.map_id_id]
  have h : Configuration.mapSymbols (id : α ⊕ Γ → α ⊕ Γ) id = id :=
    funext Configuration.mapSymbols_id
  rw [h, Series.pushforward_id]

theorem mapHeads_comp (f : α → β) (g : β → γ) (σ : SortedSeries Γ α) :
    mapHeads (g ∘ f) σ = mapHeads g (mapHeads f σ) := by
  apply Subtype.ext
  rw [mapHeads_val, mapHeads_val, mapHeads_val, Series.pushforward_pushforward]
  congr 1
  funext E
  rw [Function.comp_apply, Configuration.mapSymbols_mapSymbols, Sum.map_comp_map]
  rfl

theorem injective_sumMap {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sum.map f (id : Γ → Γ)) :=
  hf.sumMap Function.injective_id

theorem mapHeads_injective {f : α → β} (hf : Function.Injective f) :
    Function.Injective (mapHeads f : SortedSeries Γ α → SortedSeries Γ β) := by
  intro σ τ h
  have hF := Configuration.mapSymbols_injective (injective_sumMap (Γ := Γ) hf)
    (injective_sumMap hf)
  apply Subtype.ext
  funext E
  rw [← Series.pushforward_apply_of_injective hF σ.1 E,
    ← Series.pushforward_apply_of_injective hF τ.1 E, ← mapHeads_val, ← mapHeads_val, h]

theorem hasLiteral_mapHeads {f : α → β} (hf : Function.Injective f) {σ : SortedSeries Γ α}
    {b : β} {s : Sign} : HasLiteral (mapHeads f σ) b s ↔ ∃ a, f a = b ∧ HasLiteral σ a s := by
  have hF := Configuration.mapSymbols_injective (injective_sumMap (Γ := Γ) hf)
    (injective_sumMap hf)
  constructor
  · rintro ⟨D, hD, hp⟩
    obtain ⟨E, rfl, hE⟩ := Series.exists_of_pushforward_ne_zero hD
    rw [Configuration.heads_mapSymbols] at hp
    obtain ⟨⟨s', c⟩, hc, hq⟩ := hp
    simp only [Prod.map, id, Prod.mk.injEq] at hq
    obtain ⟨rfl, hq⟩ := hq
    rcases c with a | g
    · simp only [Sum.map_inl, Sum.inl.injEq] at hq
      exact ⟨a, hq, E, hE, hc⟩
    · simp at hq
  · rintro ⟨a, rfl, E, hE, hp⟩
    refine ⟨E.mapSymbols (Sum.map f id) (Sum.map f id), ?_, ?_⟩
    · rwa [mapHeads_val, Series.pushforward_apply_of_injective hF]
    · rw [Configuration.heads_mapSymbols]
      exact ⟨_, hp, rfl⟩

/-- The restriction of a sorted series along a map of heads: the weight of the image. -/
noncomputable def comapHeads (f : α → β) (σ : SortedSeries Γ β) : SortedSeries Γ α :=
  ⟨fun E => σ.1 (E.mapSymbols (Sum.map f id) (Sum.map f id)),
    mem_sortedSubmonoid.2 fun E hE => (Configuration.sorted_mapSymbols_iff f E).1 (σ.sorted hE)⟩

/-- **A sorted series with its literals in the range of an injection is a relabelling along
it**: its clauses are images, because terms do not move (`Clause.exists_preimage`). -/
theorem exists_mapHeads {f : α → β} (hf : Function.Injective f) (σ : SortedSeries Γ β)
    (h : ∀ b s, HasLiteral σ b s → b ∈ Set.range f) : ∃ τ, mapHeads f τ = σ := by
  have hF := Configuration.mapSymbols_injective (injective_sumMap (Γ := Γ) hf)
    (injective_sumMap hf)
  have hpre : ∀ D, σ.1 D ≠ 0 →
      ∃ E, Configuration.mapSymbols (Sum.map f id) (Sum.map f id) E = D := by
    intro D hD
    have hs := Configuration.sorted_out (σ.sorted hD)
    obtain ⟨L₀, hL₀⟩ := Clause.exists_preimage hf hs fun a ha => by
      obtain ⟨c, hc⟩ := (hs _ ha).1
      have hp : (a.sign, Sum.inl c) ∈ D.heads := by
        rw [← Configuration.mk_out D, Configuration.heads_mk]
        exact ⟨_, ha, by rw [hc]; rfl⟩
      obtain ⟨b, rfl⟩ := h c a.sign ⟨D, hD, hp⟩
      exact ⟨b, hc.symm⟩
    exact ⟨Configuration.mk L₀, by rw [Configuration.mapSymbols_mk, hL₀, Configuration.mk_out]⟩
  refine ⟨comapHeads f σ, Subtype.ext (funext fun D => ?_)⟩
  rw [mapHeads_val]
  by_cases hD : σ.1 D = 0
  · rw [hD]
    exact Series.pushforward_apply_eq_zero fun E hE => by
      show σ.1 _ = 0
      rw [hE, hD]
  · obtain ⟨E, rfl⟩ := hpre D hD
    exact Series.pushforward_apply_of_injective hF _ E

/-! ### Wires -/

/-- The configuration of the wire `[a⁻(y), b⁺(y)]`. -/
def wireConfiguration (a b : α) : Configuration (α ⊕ Γ) :=
  Configuration.mk [.literal ⟨.neg, Sum.inl a, .var 0⟩, .literal ⟨.pos, Sum.inl b, .var 0⟩]

/-- **The wire** `[a⁻(y), b⁺(y)]` (Paper III at main bf83d994, Definition 2.7 (LOG-007)), with
the weight `1`. -/
noncomputable def wire (a b : α) : SortedSeries Γ α :=
  ⟨Series.single (wireConfiguration a b) 1, mem_sortedSubmonoid.2 fun D hD => by
    rw [(Series.single_apply_ne_zero_iff one_ne_zero).1 hD, wireConfiguration,
      Configuration.sorted_mk]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨⟨a, rfl⟩, trivial⟩
    · exact ⟨⟨b, rfl⟩, trivial⟩⟩

theorem wire_val (a b : α) :
    (wire a b : SortedSeries Γ α).1 = Series.single (wireConfiguration a b) 1 :=
  rfl

theorem mapHeads_wire (f : α → β) (a b : α) :
    mapHeads f (wire a b : SortedSeries Γ α) = wire (f a) (f b) := by
  apply Subtype.ext
  rw [mapHeads_val, wire_val, wire_val, Series.pushforward_single]
  rfl

theorem hasLiteral_wire {a b c : α} {s : Sign} (h : HasLiteral (wire a b : SortedSeries Γ α) c s) :
    (c = a ∧ s = .neg) ∨ (c = b ∧ s = .pos) := by
  obtain ⟨E, hE, hp⟩ := h
  rw [wire_val, Series.single_apply_ne_zero_iff one_ne_zero] at hE
  rw [hE, wireConfiguration, Configuration.heads_mk] at hp
  obtain ⟨x, hx, hpx⟩ := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · simp only [Item.head, Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq] at hpx
    exact Or.inl ⟨hpx.2.symm, hpx.1.symm⟩
  · simp only [Item.head, Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq] at hpx
    exact Or.inr ⟨hpx.2.symm, hpx.1.symm⟩

/-! ### Execution -/

/-- **The execution** of a sorted series on a set `R` of head symbols (Paper III at main
bf83d994, Definition 2.5 (LOG-005)): the execution at 1 on the heads in `R`. -/
noncomputable def execute (R : Set α) (σ : SortedSeries Γ α) : SortedSeries Γ α :=
  letI := Classical.decEq (α ⊕ Γ)
  ⟨σ.1.execution (Sum.inl '' R),
    mem_sortedSubmonoid.2 fun _ hD => Series.sorted_execution (fun _ hE => σ.sorted hE) _ hD⟩

/-- The execution of a sorted series is the execution at 1, with any decision of equality. -/
theorem execute_val [DecidableEq (α ⊕ Γ)] (R : Set α) (σ : SortedSeries Γ α) :
    (execute R σ).1 = σ.1.execution (Sum.inl '' R) := by
  show @Series.execution _ (Classical.decEq _) σ.1 _ = _
  congr
  exact Subsingleton.elim _ _

theorem hasLiteral_execute {R : Set α} {σ : SortedSeries Γ α} {a : α} {s : Sign}
    (h : HasLiteral (execute R σ) a s) : a ∉ R ∧ HasLiteral σ a s := by
  classical
  obtain ⟨D, hD, hp⟩ := h
  rw [execute_val] at hD
  exact ⟨fun ha => Configuration.free_iff_heads.1 (Series.execution_noLiteralOn σ.1 _ D hD) _ hp
    ⟨a, ha, rfl⟩, Series.heads_execution hD hp⟩

theorem execute_empty (σ : SortedSeries Γ α) : execute ∅ σ = σ := by
  classical
  apply Subtype.ext
  rw [execute_val, Set.image_empty, Series.execution_empty]

theorem execute_add_execute (R S : Set α) (σ τ : SortedSeries Γ α)
    (hτ : ∀ a ∈ R, ∀ s, ¬HasLiteral τ a s) :
    execute S (execute R σ + τ) = execute (R ∪ S) (σ + τ) := by
  classical
  apply Subtype.ext
  rw [execute_val, execute_val, AddSubmonoid.coe_add, AddSubmonoid.coe_add, execute_val,
    Set.image_union]
  exact Series.execution_staging σ.1 τ.1 (noLiteralOn_of hτ)

theorem execute_union (R S : Set α) (σ τ : SortedSeries Γ α)
    (hσ : ∀ a ∈ S, ∀ s, ¬HasLiteral σ a s) (hτ : ∀ a ∈ R, ∀ s, ¬HasLiteral τ a s) :
    execute (R ∪ S) (σ + τ) = execute R σ + execute S τ := by
  classical
  apply Subtype.ext
  rw [execute_val, AddSubmonoid.coe_add, AddSubmonoid.coe_add, execute_val, execute_val,
    Set.image_union]
  exact Series.execution_independent σ.1 τ.1 (noLiteralOn_of hσ) (noLiteralOn_of hτ)

theorem mapHeads_execute {f : α → β} (hf : Function.Injective f) (R : Set α)
    (σ : SortedSeries Γ α) : mapHeads f (execute R σ) = execute (f '' R) (mapHeads f σ) := by
  classical
  apply Subtype.ext
  have himg : (Sum.inl '' (f '' R) : Set (β ⊕ Γ)) = Sum.map f id '' (Sum.inl '' R) := by
    rw [Set.image_image, Set.image_image]
    rfl
  rw [mapHeads_val, execute_val, execute_val, mapHeads_val, himg,
    Series.execution_mapSymbols (injective_sumMap hf) (injective_sumMap hf)]

/-! ### The identity law -/

section Identity

variable {X T : Type u}

/-- The signs of the wires of the identity law: `s t` at the first copy of `t`. -/
def wireSign (s : T → Sign) : ((X ⊕ T) ⊕ T) ⊕ Γ → Sign
  | .inl (.inl (.inr t)) => s t
  | _ => .pos

/-- The relabelling that moves the first copy of `T` to the second and fixes the other
symbols. -/
def moveCopy : ((X ⊕ T) ⊕ T) ⊕ Γ → ((X ⊕ T) ⊕ T) ⊕ Γ
  | .inl (.inl (.inr t)) => .inl (.inr t)
  | c => c

/-- The heads of the first copy of `T` in `(X ⊕ T) ⊕ T`. -/
def firstCopy (X T Γ : Type u) : Set (((X ⊕ T) ⊕ T) ⊕ Γ) :=
  Sum.inl '' Set.range fun t : T => (Sum.inl (Sum.inr t) : (X ⊕ T) ⊕ T)

/-- The first copy of `T` is a copy of `T`. -/
noncomputable def firstCopyEquiv : T ≃ firstCopy X T Γ :=
  Equiv.ofBijective (fun t => ⟨Sum.inl (Sum.inl (Sum.inr t)), ⟨_, ⟨t, rfl⟩, rfl⟩⟩)
    ⟨fun t t' h => by simpa using congrArg Subtype.val h, by
      rintro ⟨_, _, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩⟩

/-- The wire of the sign `s t` from the first copy of `t` to the second is the package's wire
of `t`, up to the order of its two literals. -/
theorem signedWire_val (s : T → Sign) (t : T) :
    (Contraction.Logic.signedWire (wire (Γ := Γ)) (s t) (Sum.inl (Sum.inr t) : (X ⊕ T) ⊕ T)
        (Sum.inr t)).1 =
      Series.single (Configuration.mk
        (AtOne.wire (wireSign s) moveCopy (Sum.inl (Sum.inl (Sum.inr t))))) 1 := by
  show _ = Series.single (Configuration.mk
    [.literal ⟨(s t).flip, _, .var 0⟩, .literal ⟨s t, _, .var 0⟩]) 1
  cases s t with
  | pos => rfl
  | neg =>
    show Series.single (wireConfiguration _ _) 1 = _
    rw [wireConfiguration, mk_eq_mk_of_perm (List.Perm.swap _ _ [])]
    rfl

/-- The wires of the class's identity law are the package's wires of the first copy. -/
theorem sum_signedWire_val [Fintype T] (s : T → Sign) :
    (∑ t, Contraction.Logic.signedWire (wire (Γ := Γ)) (s t)
        (Sum.inl (Sum.inr t) : (X ⊕ T) ⊕ T) (Sum.inr t)).1 =
      Series.wires (firstCopy X T Γ) (wireSign s) moveCopy := by
  funext E
  rw [AddSubmonoid.coe_finsetSum, Finset.sum_apply]
  refine (Finset.sum_congr rfl fun t _ => congrFun (signedWire_val s t) E).trans ?_
  rw [Series.sum_single_apply]
  show _ = ∑' a : {a : firstCopy X T Γ //
    Configuration.mk (AtOne.wire (wireSign s) moveCopy a.1) = E}, (1 : ℝ≥0∞)
  exact (Equiv.subtypeEquiv (p := fun t : T =>
      Configuration.mk (AtOne.wire (wireSign s) moveCopy (Sum.inl (Sum.inl (Sum.inr t)))) = E)
    (q := fun a : firstCopy X T Γ => Configuration.mk (AtOne.wire (wireSign s) moveCopy a.1) = E)
    firstCopyEquiv fun _ => Iff.rfl).tsum_eq fun _ => (1 : ℝ≥0∞)

/-- **The identity law** for sorted series (Paper III at main bf83d994, Theorem 2.8 (LOG-008),
proof, the step *Identities*): the package's identity law `Series.execution_add_wires`, for the
relabelling that moves the first copy of `T` to the second. -/
theorem execute_add_wires [Fintype T] (σ : SortedSeries Γ (X ⊕ T)) (s : T → Sign)
    (hs : ∀ t s', HasLiteral σ (Sum.inr t) s' → s' = s t) :
    execute (Set.range fun t : T => (Sum.inl (Sum.inr t) : (X ⊕ T) ⊕ T))
        (mapHeads Sum.inl σ + ∑ t, Contraction.Logic.signedWire wire (s t)
          (Sum.inl (Sum.inr t)) (Sum.inr t)) =
      mapHeads (Sum.map Sum.inl id) σ := by
  classical
  have hS : ∀ E, σ.1.pushforward (Configuration.mapSymbols (Sum.map Sum.inl id)
      (Sum.map Sum.inl id)) E ≠ 0 → ∀ p ∈ E.heads, p.2 ∈ firstCopy X T Γ →
        p.1 = wireSign s p.2 := by
    intro E hE p hp hpS
    obtain ⟨E₀, rfl, hE₀⟩ := Series.exists_of_pushforward_ne_zero hE
    rw [Configuration.heads_mapSymbols] at hp
    obtain ⟨⟨s', c⟩, hc, rfl⟩ := hp
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hpS
    rcases c with c | g
    · simp only [Prod.map, id, Sum.map_inl, Sum.inl.injEq] at ht
      subst ht
      exact hs t s' ⟨E₀, hE₀, hc⟩
    · simp [Prod.map] at ht
  have hfix : ∀ E, σ.1.pushforward (Configuration.mapSymbols (Sum.map Sum.inl id)
      (Sum.map Sum.inl id)) E ≠ 0 → ∀ p ∈ E.heads, p.2 ∉ firstCopy X T Γ →
        moveCopy p.2 = p.2 := by
    rintro - - ⟨s', ((x | t) | t') | g⟩ - hp
    · rfl
    · exact (hp ⟨_, ⟨t, rfl⟩, rfl⟩).elim
    all_goals rfl
  have hρ : ∀ a ∈ firstCopy X T Γ, moveCopy a ∉ firstCopy X T Γ := by
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨_, ⟨t', rfl⟩, h⟩
    simp [moveCopy] at h
  apply Subtype.ext
  rw [execute_val, AddSubmonoid.coe_add, sum_signedWire_val, mapHeads_val, mapHeads_val]
  refine (Series.execution_add_wires (S := firstCopy X T Γ) (sgn := wireSign s)
    (ρ := moveCopy) _ hS hfix hρ).trans ?_
  show Series.pushforward (Configuration.relabel moveCopy) _ = _
  rw [Series.pushforward_pushforward]
  refine Series.pushforward_congr fun E hE => ?_
  rw [Function.comp_apply, Configuration.relabel_eq_mapSymbols,
    Configuration.mapSymbols_mapSymbols]
  exact Configuration.mapSymbols_congr (σ.sorted hE) (fun a => by rcases a with x | t <;> rfl)
    fun _ => rfl

end Identity

end SortedSeries

/-! ## The instance -/

open Function (Embedding)

/-- **The series at 1 satisfy the rules of execution**: the sorted series, with a fixed type
`Γ` of term symbols, are an instance of `Contraction.Logic.ExecutionRules` (Paper III at main
bf83d994, Lemma 2.6 (LOG-006) with the paragraph on relabelling after it, and the steps
*Composition* and *Identities* of the proof of Theorem 2.8 (LOG-008)). -/
noncomputable instance SortedSeries.executionRules (Γ : Type u) :
    Contraction.Logic.ExecutionRules (SortedSeries Γ) where
  relabel e := SortedSeries.mapHeads e
  relabel_refl σ := SortedSeries.mapHeads_id σ
  relabel_trans e e' σ := SortedSeries.mapHeads_comp e e' σ
  relabel_injective e := SortedSeries.mapHeads_injective e.injective
  HasLiteral := SortedSeries.HasLiteral
  not_hasLiteral_zero := SortedSeries.not_hasLiteral_zero
  hasLiteral_add := SortedSeries.hasLiteral_add
  hasLiteral_relabel e := SortedSeries.hasLiteral_mapHeads e.injective
  exists_relabel e σ h := SortedSeries.exists_mapHeads e.injective σ h
  wire := SortedSeries.wire
  relabel_wire e a b := SortedSeries.mapHeads_wire e a b
  hasLiteral_wire := SortedSeries.hasLiteral_wire
  execute := SortedSeries.execute
  hasLiteral_execute := SortedSeries.hasLiteral_execute
  execute_empty := SortedSeries.execute_empty
  execute_add_execute := SortedSeries.execute_add_execute
  execute_union R S σ τ _ hσ hτ := SortedSeries.execute_union R S σ τ hσ hτ
  relabel_execute e R σ := SortedSeries.mapHeads_execute e.injective R σ
  execute_add_wires σ s hs := SortedSeries.execute_add_wires σ s hs

end Contraction.AtOne
