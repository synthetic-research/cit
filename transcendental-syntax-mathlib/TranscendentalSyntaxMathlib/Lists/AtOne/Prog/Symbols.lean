import TranscendentalSyntaxMathlib.Lists.AtOne.Relabelling
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Unifier

/-!
# Maps of symbols, with heads and terms apart

Paper III (Logic) at main bf83d994, the paragraph on relabelling after Lemma 2.6 (LOG-006): a map
`ρ` of the symbols *relabels* a series by replacing the symbol `a` of each literal `a^±(t)` with
`ρ(a)`; terms, and the symbols inside them, are left alone. When `ρ` is a bijection,
`(ρσ)_{ρ(R)} = ρ(σ_R)`.

This module maps the symbols of literals (their *heads*) along a map `φ` and the symbols inside
terms along a map `ψ`, possibly between two different types of symbols, and proves that execution
at 1 commutes with the pair when both maps are injective:

* **Terms** (`Term.mapSymbols`): a map of symbols acts on terms and commutes with substitution
  and renaming. A term is *within* `p` (`Term.Within`) when all its symbols satisfy `p`.
* **Principal unifiers keep the symbols of their equations** (`within_of_principal`): if every
  symbol of a finite list of equations satisfies `p`, so does every symbol of the values of a
  principal unifier. The proof cuts the other symbols out of the unifier (`Term.cut`); the cut
  substitution still solves the equations, so it is an instance of the principal unifier, and
  substitution never removes a symbol.
* **Unifiers along an injective map** (`principal_mapSymbols`): the image of a principal unifier
  is a principal unifier of the image of the equations. Symbols outside the range are sent back
  by `Term.pull`.
* **Literals, items, lists, configurations** (`Literal.mapSymbols`, `Item.mapSymbols`,
  `Clause.mapSymbols`, `Configuration.mapSymbols`): heads along `φ`, terms along `ψ`.
  Complementarity is kept and reflected when both maps are injective
  (`Literal.complementary_mapSymbols_iff`). Paper III's relabelling along `ρ` is the pair
  `(ρ, id)` (`Configuration.relabel_eq_mapSymbols`).
* **Series** (`Series.pushforward`): the image of a series along a map of configurations sums
  the weights of the configurations with one image. The package's `Series.map` is, by
  definition, the pushforward along a relabelling.
* **Interactions** over the image of a programme are those of the programme, with the images of
  their literals and equations (`Interaction.literal_mapSymbols`,
  `Interaction.equations_mapSymbols`). For injective maps an interaction is accepted on `φ(R)`
  exactly when it is accepted on `R` (`Interaction.accepted_mapSymbols_iff`), and its resolvent
  is a variant of the image of the resolvent (`Interaction.resolvent_mapSymbols_variant`).
* **Execution commutes with injective maps of heads and of terms**
  (`Programme.execution_mapSymbols`, `Series.execution_mapSymbols`): the image of `σ_R` is the
  execution of the image of `σ` on `φ(R)`, for `φ` and `ψ` injective, between any two types of
  symbols. Paper III states it for bijections of its one set of symbols, with `ψ` the identity.

Core declarations used: `Term`, `Term.subst`, `Term.rename`, `Literal`, `Literal.Complementary`,
`Item`, `Item.subst`, `Item.rename`, `Item.literal?`, `Clause`, `FiniteUnification.Solves`,
`FiniteUnification.Principal`, `Interaction.item`, `Interaction.literal`,
`Interaction.argument`, `Interaction.equations`, `Interaction.occurrences`,
`Interaction.unlinked`, `Interaction.Accepted`, `Interaction.resolventWith`,
`Interaction.resolvent`, `Interaction.unifier_principal`, `Interaction.solvable_iff_unifier`,
`Interaction.resolventWith_variant`, `Execution`. Package declarations used: `Configuration`,
`Configuration.heads`, `Configuration.relabel`, `Variant`, `Item.head`, `Series`, `Programme`,
`Programme.execution`, `Programme.residual_mk`, `Programme.classWeight_mk`,
`Programme.Presents.execution_eq`, `exists_tidy_principal`, `mk_eq_mk_of_clauseVariant`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification
open scoped ENNReal

universe u v w

/-! ## Terms -/

section Terms

variable {S : Type u} {S' : Type v} {S'' : Type w}

/-- The image of a term along a map `f` of symbols: each symbol `a` becomes `f a`. -/
def Term.mapSymbols (f : S → S') : Term S → Term S'
  | .var x => .var x
  | .symbol a => .symbol (f a)
  | .pair t t' => .pair (Term.mapSymbols f t) (Term.mapSymbols f t')

@[simp] theorem Term.mapSymbols_var (f : S → S') (x : ℕ) :
    Term.mapSymbols f (.var x) = .var x := rfl

@[simp] theorem Term.mapSymbols_symbol (f : S → S') (a : S) :
    Term.mapSymbols f (.symbol a) = .symbol (f a) := rfl

@[simp] theorem Term.mapSymbols_pair (f : S → S') (t t' : Term S) :
    Term.mapSymbols f (.pair t t') = .pair (Term.mapSymbols f t) (Term.mapSymbols f t') := rfl

/-- A map of symbols commutes with substitution. -/
theorem Term.mapSymbols_subst (f : S → S') (ρ : ℕ → Term S) (t : Term S) :
    Term.mapSymbols f (t.subst ρ) = (Term.mapSymbols f t).subst fun x => Term.mapSymbols f (ρ x) := by
  induction t with
  | var x => rfl
  | symbol a => rfl
  | pair t t' ht ht' => simp [ht, ht']

/-- A map of symbols commutes with renaming. -/
theorem Term.mapSymbols_rename (f : S → S') (g : ℕ → ℕ) (t : Term S) :
    Term.mapSymbols f (t.rename g) = (Term.mapSymbols f t).rename g := by
  rw [Term.rename, Term.mapSymbols_subst, Term.rename]
  rfl

theorem Term.mapSymbols_id (t : Term S) : Term.mapSymbols id t = t := by
  induction t with
  | var x => rfl
  | symbol a => rfl
  | pair t t' ht ht' => simp [ht, ht']

theorem Term.mapSymbols_mapSymbols (f : S → S') (g : S' → S'') (t : Term S) :
    Term.mapSymbols g (Term.mapSymbols f t) = Term.mapSymbols (g ∘ f) t := by
  induction t with
  | var x => rfl
  | symbol a => rfl
  | pair t t' ht ht' => simp [ht, ht']

/-- All the symbols of a term satisfy `p`. -/
def Term.Within (p : S → Prop) : Term S → Prop
  | .var _ => True
  | .symbol a => p a
  | .pair t t' => Term.Within p t ∧ Term.Within p t'

/-- Substitution never removes a symbol. -/
theorem Term.Within.of_subst {p : S → Prop} {ρ : ℕ → Term S} {t : Term S}
    (h : Term.Within p (t.subst ρ)) : Term.Within p t := by
  induction t with
  | var x => trivial
  | symbol a => exact h
  | pair t t' ht ht' => exact ⟨ht h.1, ht' h.2⟩

/-- Substituting terms within `p` into a term within `p` gives a term within `p`. -/
theorem Term.Within.subst {p : S → Prop} {ρ : ℕ → Term S} {t : Term S} (ht : Term.Within p t)
    (hρ : ∀ x, Term.Within p (ρ x)) : Term.Within p (t.subst ρ) := by
  induction t with
  | var x => exact hρ x
  | symbol a => exact ht
  | pair t t' h₁ h₂ => exact ⟨h₁ ht.1, h₂ ht.2⟩

theorem Term.Within.mono {p q : S → Prop} {t : Term S} (ht : Term.Within p t)
    (hpq : ∀ a, p a → q a) : Term.Within q t := by
  induction t with
  | var x => trivial
  | symbol a => exact hpq a ht
  | pair t t' h₁ h₂ => exact ⟨h₁ ht.1, h₂ ht.2⟩

/-- The symbols of the image of a term are images. -/
theorem Term.within_mapSymbols (f : S → S') (t : Term S) :
    Term.Within (· ∈ Set.range f) (Term.mapSymbols f t) := by
  induction t with
  | var x => trivial
  | symbol a => exact ⟨a, rfl⟩
  | pair t t' ht ht' => exact ⟨ht, ht'⟩

/-- The image of a term is within `q` when the term is within the preimage of `q`. -/
theorem Term.Within.mapSymbols {f : S → S'} {q : S' → Prop} {t : Term S}
    (ht : Term.Within (fun a => q (f a)) t) : Term.Within q (Term.mapSymbols f t) := by
  induction t with
  | var x => trivial
  | symbol a => exact ht
  | pair t t' h₁ h₂ => exact ⟨h₁ ht.1, h₂ ht.2⟩

theorem Term.Within.of_mapSymbols {f : S → S'} {q : S' → Prop} {t : Term S}
    (ht : Term.Within q (Term.mapSymbols f t)) : Term.Within (fun a => q (f a)) t := by
  induction t with
  | var x => trivial
  | symbol a => exact ht
  | pair t t' h₁ h₂ => exact ⟨h₁ ht.1, h₂ ht.2⟩

open Classical in
/-- `Term.cut p t`: the term `t` with each symbol outside `p` replaced by the variable `0`. -/
noncomputable def Term.cut (p : S → Prop) : Term S → Term S
  | .var x => .var x
  | .symbol a => if p a then .symbol a else .var 0
  | .pair t t' => .pair (Term.cut p t) (Term.cut p t')

theorem Term.within_cut (p : S → Prop) (t : Term S) : Term.Within p (Term.cut p t) := by
  classical
  induction t with
  | var x => trivial
  | symbol a =>
    by_cases ha : p a
    · simp only [Term.cut, ha, ite_true]
      exact ha
    · simp only [Term.cut, ha, ite_false]
      trivial
  | pair t t' ht ht' => exact ⟨ht, ht'⟩

/-- On a term within `p`, cutting commutes with substitution. -/
theorem Term.cut_subst {p : S → Prop} {t : Term S} (ht : Term.Within p t) (ρ : ℕ → Term S) :
    Term.cut p (t.subst ρ) = t.subst fun x => Term.cut p (ρ x) := by
  classical
  induction t with
  | var x => rfl
  | symbol a =>
    have ha : p a := ht
    simp [Term.cut, ha]
  | pair t t' h₁ h₂ => simp [Term.cut, h₁ ht.1, h₂ ht.2]

open Classical in
/-- The preimage of a term along a map `f` of symbols: a symbol `f a` becomes `a`, any other
symbol the variable `0`. For an injective `f` it undoes `Term.mapSymbols f`
(`Term.pull_mapSymbols`). -/
noncomputable def Term.pull (f : S → S') : Term S' → Term S
  | .var x => .var x
  | .symbol b => match Function.partialInv f b with
    | some a => .symbol a
    | none => .var 0
  | .pair t t' => .pair (Term.pull f t) (Term.pull f t')

theorem Term.pull_mapSymbols {f : S → S'} (hf : Function.Injective f) (t : Term S) :
    Term.pull f (Term.mapSymbols f t) = t := by
  induction t with
  | var x => rfl
  | symbol a => simp [Term.pull, Function.partialInv_left hf]
  | pair t t' ht ht' => simp [Term.pull, ht, ht']

theorem Term.mapSymbols_injective {f : S → S'} (hf : Function.Injective f) :
    Function.Injective (Term.mapSymbols f) :=
  Function.LeftInverse.injective (g := Term.pull f) (Term.pull_mapSymbols hf)

/-- A term whose symbols are images is the image of its preimage. -/
theorem Term.mapSymbols_pull {f : S → S'} (hf : Function.Injective f) {t : Term S'}
    (ht : Term.Within (· ∈ Set.range f) t) : Term.mapSymbols f (Term.pull f t) = t := by
  induction t with
  | var x => rfl
  | symbol b =>
    obtain ⟨a, rfl⟩ := ht
    simp [Term.pull, Function.partialInv_left hf]
  | pair t t' h₁ h₂ => simp [Term.pull, h₁ ht.1, h₂ ht.2]

/-- The preimage of an instance of an image is an instance of the term. -/
theorem Term.pull_subst_mapSymbols {f : S → S'} (hf : Function.Injective f) (t : Term S)
    (ρ : ℕ → Term S') :
    Term.pull f ((Term.mapSymbols f t).subst ρ) = t.subst fun x => Term.pull f (ρ x) := by
  induction t with
  | var x => rfl
  | symbol a => simp [Term.pull, Function.partialInv_left hf]
  | pair t t' ht ht' => simp [Term.pull, ht, ht']

end Terms

/-! ## Equations and principal unifiers -/

section Unifiers

variable {S : Type u} {S' : Type v}

/-- The image of an equation along a map of symbols. -/
def Equation.mapSymbols (f : S → S') (e : Equation S) : Equation S' :=
  (Term.mapSymbols f e.1, Term.mapSymbols f e.2)

theorem solves_mapSymbols {eqs : List (Equation S)} {ρ : ℕ → Term S} (h : Solves eqs ρ)
    (f : S → S') :
    Solves (eqs.map (Equation.mapSymbols f)) fun x => Term.mapSymbols f (ρ x) := by
  intro e' he'
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
  simp only [Equation.mapSymbols]
  rw [← Term.mapSymbols_subst, ← Term.mapSymbols_subst, h e he]

theorem solves_pull {f : S → S'} (hf : Function.Injective f) {eqs : List (Equation S)}
    {ρ : ℕ → Term S'} (h : Solves (eqs.map (Equation.mapSymbols f)) ρ) :
    Solves eqs fun x => Term.pull f (ρ x) := by
  intro e he
  have := h _ (List.mem_map_of_mem he)
  simp only [Equation.mapSymbols] at this
  rw [← Term.pull_subst_mapSymbols hf, ← Term.pull_subst_mapSymbols hf, this]

/-- **A principal unifier keeps the symbols of its equations**: when every symbol of the
equations satisfies `p`, so does every symbol of the values of a principal unifier. -/
theorem within_of_principal {p : S → Prop} {eqs : List (Equation S)} {μ : ℕ → Term S}
    (hμ : Principal eqs μ) (heqs : ∀ e ∈ eqs, Term.Within p e.1 ∧ Term.Within p e.2) (x : ℕ) :
    Term.Within p (μ x) := by
  obtain ⟨θ, hθ⟩ := hμ.2 (fun x => Term.cut p (μ x)) fun e he => by
    rw [← Term.cut_subst (heqs e he).1, ← Term.cut_subst (heqs e he).2, hμ.1 e he]
  have h := Term.within_cut p (μ x)
  rw [show Term.cut p (μ x) = (μ x).subst θ from hθ x] at h
  exact h.of_subst

/-- **Principal unifiers along an injective map**: the image of a principal unifier is a
principal unifier of the image of the equations. -/
theorem principal_mapSymbols {f : S → S'} (hf : Function.Injective f) {eqs : List (Equation S)}
    {μ : ℕ → Term S} (hμ : Principal eqs μ) :
    Principal (eqs.map (Equation.mapSymbols f)) fun x => Term.mapSymbols f (μ x) := by
  refine ⟨solves_mapSymbols hμ.1 f, fun ρ hρ => ?_⟩
  obtain ⟨μ', hμ'⟩ := exists_tidy_principal ⟨ρ, hρ⟩
  have hp : Principal (eqs.map (Equation.mapSymbols f)) μ' := hμ'.1
  -- the values of `μ'` are images, as the equations are
  have hw : ∀ x, Term.Within (· ∈ Set.range f) (μ' x) := within_of_principal hp fun e' he' => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 he'
    exact ⟨Term.within_mapSymbols f e.1, Term.within_mapSymbols f e.2⟩
  -- so `μ'` is the image of a unifier of the equations, an instance of `μ`
  obtain ⟨θ, hθ⟩ := hμ.2 _ (solves_pull hf hp.1)
  obtain ⟨θ', hθ'⟩ := hp.2 ρ hρ
  refine ⟨fun y => (Term.mapSymbols f (θ y)).subst θ', fun x => ?_⟩
  have hθx : Term.pull f (μ' x) = (μ x).subst θ := hθ x
  rw [hθ' x, ← Term.mapSymbols_pull hf (hw x), hθx, Term.mapSymbols_subst, Term.subst_comp]

end Unifiers

/-! ## Literals, items and lists -/

section Items

variable {S : Type u} {S' : Type v} {S'' : Type w}

/-- The image of a literal: its symbol along `φ`, the symbols of its argument along `ψ`; its sign
stays. -/
def Literal.mapSymbols (φ ψ : S → S') (a : Literal S) : Literal S' :=
  ⟨a.sign, φ a.symbol, Term.mapSymbols ψ a.arg⟩

/-- The image of an item: the symbol of a literal along `φ`, the symbols inside terms along `ψ`. -/
def Item.mapSymbols (φ ψ : S → S') : Item S → Item S'
  | .term t => .term (Term.mapSymbols ψ t)
  | .literal a => .literal (Literal.mapSymbols φ ψ a)

/-- The image of a list, item by item. -/
def Clause.mapSymbols (φ ψ : S → S') (L : Clause S) : Clause S' :=
  L.map (Item.mapSymbols φ ψ)

theorem Item.mapSymbols_subst (φ ψ : S → S') (ρ : ℕ → Term S) (x : Item S) :
    Item.mapSymbols φ ψ (x.subst ρ) =
      (Item.mapSymbols φ ψ x).subst fun y => Term.mapSymbols ψ (ρ y) := by
  cases x <;>
    simp [Item.mapSymbols, Item.subst, Literal.mapSymbols, Literal.subst, Term.mapSymbols_subst]

theorem Item.mapSymbols_rename (φ ψ : S → S') (g : ℕ → ℕ) (x : Item S) :
    Item.mapSymbols φ ψ (x.rename g) = (Item.mapSymbols φ ψ x).rename g := by
  rw [Item.rename, Item.mapSymbols_subst, Item.rename]
  rfl

theorem Item.literal?_mapSymbols (φ ψ : S → S') (x : Item S) :
    (Item.mapSymbols φ ψ x).literal? = x.literal?.map (Literal.mapSymbols φ ψ) := by
  cases x <;> rfl

theorem Item.head_mapSymbols (φ ψ : S → S') (x : Item S) :
    Item.head (Item.mapSymbols φ ψ x) = (Item.head x).map (Prod.map id φ) := by
  cases x <;> rfl

theorem Item.mapSymbols_mapSymbols (φ ψ : S → S') (φ' ψ' : S' → S'') (x : Item S) :
    Item.mapSymbols φ' ψ' (Item.mapSymbols φ ψ x) = Item.mapSymbols (φ' ∘ φ) (ψ' ∘ ψ) x := by
  cases x <;> simp [Item.mapSymbols, Literal.mapSymbols, Term.mapSymbols_mapSymbols]

theorem Item.mapSymbols_id (x : Item S) : Item.mapSymbols id id x = x := by
  cases x <;> simp [Item.mapSymbols, Literal.mapSymbols, Term.mapSymbols_id]

theorem Literal.mapSymbols_injective {φ ψ : S → S'} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) : Function.Injective (Literal.mapSymbols φ ψ) := by
  rintro ⟨s, a, t⟩ ⟨s', a', t'⟩ he
  simp only [Literal.mapSymbols, Literal.mk.injEq] at he
  obtain ⟨rfl, ha, ht⟩ := he
  rw [hφ ha, Term.mapSymbols_injective hψ ht]

theorem Item.mapSymbols_injective {φ ψ : S → S'} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) : Function.Injective (Item.mapSymbols φ ψ) := by
  rintro (t | a) (t' | a') he <;>
    simp only [Item.mapSymbols, Item.term.injEq, Item.literal.injEq, reduceCtorEq] at he
  · rw [Term.mapSymbols_injective hψ he]
  · rw [Literal.mapSymbols_injective hφ hψ he]

/-- **Complementarity along injective maps**: the images of two literals are complementary
exactly when the literals are. -/
theorem Literal.complementary_mapSymbols_iff {φ ψ : S → S'} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) {a b : Literal S} :
    (Literal.mapSymbols φ ψ a).Complementary (Literal.mapSymbols φ ψ b) ↔ a.Complementary b := by
  constructor
  · rintro ⟨hs, hab, ρ, τ, he⟩
    refine ⟨hs, hφ hab, fun x => Term.pull ψ (ρ x), fun x => Term.pull ψ (τ x), ?_⟩
    rw [← Term.pull_subst_mapSymbols hψ, ← Term.pull_subst_mapSymbols hψ]
    exact congrArg (Term.pull ψ) he
  · rintro ⟨hs, hab, ρ, τ, he⟩
    refine ⟨hs, congrArg φ hab, fun x => Term.mapSymbols ψ (ρ x),
      fun x => Term.mapSymbols ψ (τ x), ?_⟩
    show (Term.mapSymbols ψ a.arg).subst _ = (Term.mapSymbols ψ b.arg).subst _
    rw [← Term.mapSymbols_subst, ← Term.mapSymbols_subst, he]

theorem variant_mapSymbols (φ ψ : S → S') {L L' : Clause S} (hv : Variant L L') :
    Variant (Clause.mapSymbols φ ψ L) (Clause.mapSymbols φ ψ L') := by
  obtain ⟨σ, hσ⟩ := hv
  refine ⟨σ, ?_⟩
  have hc : (Item.rename σ ∘ Item.mapSymbols φ ψ) = (Item.mapSymbols φ ψ ∘ Item.rename σ) :=
    funext fun x => (Item.mapSymbols_rename φ ψ σ x).symm
  rw [Clause.mapSymbols, List.map_map, hc, ← List.map_map]
  exact hσ.map _

end Items

end Contraction.AtOne

/-! ## Configurations -/

namespace Contraction

open TranscendentalSyntax AtOne

universe u v w

section Configurations

variable {S : Type u} {S' : Type v} {S'' : Type w}

/-- The image of a configuration: the symbols of literals along `φ`, the symbols inside terms
along `ψ`. -/
def Configuration.mapSymbols (φ ψ : S → S') (E : Configuration S) : Configuration S' :=
  Quotient.liftOn E (fun L => Configuration.mk (Clause.mapSymbols φ ψ L))
    fun _ _ hv => Configuration.mk_eq_mk.2 (variant_mapSymbols φ ψ hv)

@[simp] theorem Configuration.mapSymbols_mk (φ ψ : S → S') (L : Clause S) :
    (Configuration.mk L).mapSymbols φ ψ = Configuration.mk (Clause.mapSymbols φ ψ L) :=
  rfl

theorem Configuration.mapSymbols_mapSymbols (φ ψ : S → S') (φ' ψ' : S' → S'')
    (E : Configuration S) :
    (E.mapSymbols φ ψ).mapSymbols φ' ψ' = E.mapSymbols (φ' ∘ φ) (ψ' ∘ ψ) := by
  obtain ⟨L, rfl⟩ := Configuration.mk_surjective E
  simp only [Configuration.mapSymbols_mk, Clause.mapSymbols, List.map_map]
  congr 2
  exact funext fun x => Item.mapSymbols_mapSymbols φ ψ φ' ψ' x

theorem Configuration.mapSymbols_id (E : Configuration S) : E.mapSymbols id id = E := by
  obtain ⟨L, rfl⟩ := Configuration.mk_surjective E
  rw [Configuration.mapSymbols_mk]
  congr 1
  exact (List.map_congr_left fun x _ => Item.mapSymbols_id x).trans (List.map_id L)

/-- Along injective maps, the image of configurations is injective. -/
theorem Configuration.mapSymbols_injective {φ ψ : S → S'} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) : Function.Injective (Configuration.mapSymbols φ ψ) := by
  intro E E' hE
  obtain ⟨L, rfl⟩ := Configuration.mk_surjective E
  obtain ⟨L', rfl⟩ := Configuration.mk_surjective E'
  rw [Configuration.mapSymbols_mk, Configuration.mapSymbols_mk, Configuration.mk_eq_mk] at hE
  obtain ⟨σ, hσ⟩ := hE
  refine Configuration.mk_eq_mk.2 ⟨σ, ?_⟩
  have hc : (Item.rename σ ∘ Item.mapSymbols φ ψ) = (Item.mapSymbols φ ψ ∘ Item.rename σ) :=
    funext fun x => (Item.mapSymbols_rename φ ψ σ x).symm
  rw [Clause.mapSymbols, Clause.mapSymbols, List.map_map, hc, ← List.map_map] at hσ
  exact (List.map_perm_map_iff (Item.mapSymbols_injective hφ hψ)).1 hσ

/-- The heads of the image are the images of the heads. -/
theorem Configuration.heads_mapSymbols (φ ψ : S → S') (E : Configuration S) :
    (E.mapSymbols φ ψ).heads = Prod.map id φ '' E.heads := by
  obtain ⟨L, rfl⟩ := Configuration.mk_surjective E
  rw [Configuration.mapSymbols_mk, Configuration.heads_mk, Configuration.heads_mk]
  ext p
  simp only [listHeads, Clause.mapSymbols, List.mem_map, Set.mem_image]
  show (∃ _, _) ↔ _
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hp⟩
    rw [Item.head_mapSymbols] at hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨q, ⟨x, hx, hq⟩, rfl⟩
  · rintro ⟨q, ⟨x, hx, hq⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [Item.head_mapSymbols, hq]; rfl⟩

/-- Paper III's relabelling along `ρ` maps heads along `ρ` and leaves terms alone. -/
theorem Configuration.relabel_eq_mapSymbols (ρ : S → S) (E : Configuration S) :
    E.relabel ρ = E.mapSymbols ρ id := by
  obtain ⟨L, rfl⟩ := Configuration.mk_surjective E
  rw [Configuration.relabel_mk, Configuration.mapSymbols_mk]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  cases x with
  | term t => exact congrArg Item.term (Term.mapSymbols_id t).symm
  | literal a =>
    show Item.literal { a with symbol := ρ a.symbol } = Item.literal (Literal.mapSymbols ρ id a)
    simp [Literal.mapSymbols, Term.mapSymbols_id]

end Configurations

end Contraction

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification
open scoped ENNReal

universe u v w

/-! ## The image of a series -/

section Fibres

/-- Summing over a composite fibre is summing over the fibres of the two maps. -/
theorem tsum_fibre {X Y Z : Type*} (r : X → Y) (F : Y → Z) (w : X → ℝ≥0∞) (D : Z) :
    ∑' x : {x // F (r x) = D}, w x.1 = ∑' y : {y // F y = D}, ∑' x : {x // r x = y.1}, w x.1 := by
  let e : {x // F (r x) = D} ≃ Σ y : {y // F y = D}, {x // r x = y.1} :=
    { toFun := fun x => ⟨⟨r x.1, x.2⟩, ⟨x.1, rfl⟩⟩
      invFun := fun p => ⟨p.2.1, by rw [p.2.2]; exact p.1.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
        have hx' : r x = y := hx
        subst hx'
        rfl }
  calc ∑' x : {x // F (r x) = D}, w x.1 = ∑' x : {x // F (r x) = D}, w (e x).2.1 := rfl
    _ = ∑' p : (Σ y : {y // F y = D}, {x // r x = y.1}), w p.2.1 :=
        e.tsum_eq fun p => w p.2.1
    _ = _ := tsum_sigma' fun p : (Σ y : {y // F y = D}, {x // r x = y.1}) => w p.2.1

end Fibres

namespace Series

variable {S : Type u} {S' : Type v} {S'' : Type w}

/-- **The image of a series** along a map `F` of configurations: its weight at `D` is the sum of
the weights at the configurations that `F` sends to `D`. -/
noncomputable def pushforward (F : Configuration S → Configuration S') (σ : Series S) :
    Series S' :=
  fun D => ∑' E : {E // F E = D}, σ E

theorem pushforward_apply (F : Configuration S → Configuration S') (σ : Series S)
    (D : Configuration S') : σ.pushforward F D = ∑' E : {E // F E = D}, σ E :=
  rfl

/-- Along an injective map, the image keeps the weight of each configuration. -/
theorem pushforward_apply_of_injective {F : Configuration S → Configuration S'}
    (hF : Function.Injective F) (σ : Series S) (E : Configuration S) :
    σ.pushforward F (F E) = σ E := by
  show ∑' E' : {E' // F E' = F E}, σ E' = σ E
  rw [tsum_eq_single (⟨E, rfl⟩ : {E' // F E' = F E})
    fun E' hE' => absurd (Subtype.ext (hF E'.2)) hE']

theorem pushforward_apply_eq_zero {F : Configuration S → Configuration S'} {σ : Series S}
    {D : Configuration S'} (hD : ∀ E, F E = D → σ E = 0) : σ.pushforward F D = 0 :=
  tsum_eq_zero_iff.2 fun E => hD E.1 E.2

theorem exists_of_pushforward_ne_zero {F : Configuration S → Configuration S'} {σ : Series S}
    {D : Configuration S'} (h : σ.pushforward F D ≠ 0) : ∃ E, F E = D ∧ σ E ≠ 0 := by
  by_contra hno
  exact h (pushforward_apply_eq_zero fun E hE => by
    by_contra hE'
    exact hno ⟨E, hE, hE'⟩)

theorem pushforward_add (F : Configuration S → Configuration S') (σ τ : Series S) :
    (σ + τ).pushforward F = σ.pushforward F + τ.pushforward F := by
  funext D
  exact tsum_add

theorem pushforward_zero (F : Configuration S → Configuration S') :
    (0 : Series S).pushforward F = 0 := by
  funext D
  exact tsum_eq_zero_iff.2 fun _ => rfl

theorem pushforward_id (σ : Series S) : σ.pushforward id = σ := by
  funext D
  exact pushforward_apply_of_injective Function.injective_id σ D

/-- The image of an image is the image along the composite. -/
theorem pushforward_pushforward (F : Configuration S → Configuration S')
    (G : Configuration S' → Configuration S'') (σ : Series S) :
    (σ.pushforward F).pushforward G = σ.pushforward (G ∘ F) := by
  funext D
  exact (tsum_fibre F G σ D).symm

/-- The image depends only on the values of the map at the clauses. -/
theorem pushforward_congr {F F' : Configuration S → Configuration S'} {σ : Series S}
    (h : ∀ E, σ E ≠ 0 → F E = F' E) : σ.pushforward F = σ.pushforward F' := by
  funext D
  refine (tsum_subtype {E | F E = D} σ).trans ((tsum_congr fun E => ?_).trans
    (tsum_subtype {E | F' E = D} σ).symm)
  by_cases hE : σ E = 0
  · rw [Set.indicator_apply_eq_zero.2 fun _ => hE, Set.indicator_apply_eq_zero.2 fun _ => hE]
  · by_cases hD : F E = D
    · rw [Set.indicator_of_mem (by exact hD),
        Set.indicator_of_mem (by exact (h E hE).symm.trans hD)]
    · rw [Set.indicator_of_notMem (by exact hD),
        Set.indicator_of_notMem (by exact fun h' => hD ((h E hE).trans h'))]

end Series

/-! ## Interactions over the image of a programme -/

namespace Interaction

variable {S : Type u} {S' : Type v} {ι : Type w} (φ ψ : S → S') {P : ι → Clause S}
  (δ : TranscendentalSyntax.Interaction ι)

theorem item_mapSymbols (o : Occurrence) :
    δ.item (fun i => Clause.mapSymbols φ ψ (P i)) o = (δ.item P o).map (Item.mapSymbols φ ψ) := by
  simp only [TranscendentalSyntax.Interaction.item, Clause.mapSymbols]
  cases δ.instances[o.inst]? <;> simp [List.getElem?_map]

theorem literal_mapSymbols (o : Occurrence) :
    δ.literal (fun i => Clause.mapSymbols φ ψ (P i)) o =
      (δ.literal P o).map (Literal.mapSymbols φ ψ) := by
  simp only [TranscendentalSyntax.Interaction.literal, item_mapSymbols]
  cases δ.item P o with
  | none => rfl
  | some x => exact Item.literal?_mapSymbols φ ψ x

theorem argument_mapSymbols (o : Occurrence) :
    δ.argument (fun i => Clause.mapSymbols φ ψ (P i)) o =
      (δ.argument P o).map (Term.mapSymbols ψ) := by
  simp only [TranscendentalSyntax.Interaction.argument, literal_mapSymbols, Option.map_map]
  congr 1
  funext a
  exact (Term.mapSymbols_rename ψ _ a.arg).symm

theorem equations_mapSymbols :
    δ.equations (fun i => Clause.mapSymbols φ ψ (P i)) =
      (δ.equations P).map (Equation.mapSymbols ψ) := by
  simp only [TranscendentalSyntax.Interaction.equations, argument_mapSymbols, List.map_filterMap]
  refine List.filterMap_congr rfl fun l _ => ?_
  cases δ.argument P l.1 <;> cases δ.argument P l.2 <;> rfl

theorem occurrences_mapSymbols :
    δ.occurrences (fun i => Clause.mapSymbols φ ψ (P i)) = δ.occurrences P := by
  simp only [TranscendentalSyntax.Interaction.occurrences, Clause.mapSymbols, List.length_map]

theorem unlinked_mapSymbols :
    δ.unlinked (fun i => Clause.mapSymbols φ ψ (P i)) = δ.unlinked P := by
  simp only [TranscendentalSyntax.Interaction.unlinked, occurrences_mapSymbols]

theorem resolventWith_mapSymbols (μ : ℕ → Term S) :
    δ.resolventWith (fun i => Clause.mapSymbols φ ψ (P i)) (fun x => Term.mapSymbols ψ (μ x)) =
      Clause.mapSymbols φ ψ (δ.resolventWith P μ) := by
  unfold TranscendentalSyntax.Interaction.resolventWith
  rw [unlinked_mapSymbols]
  show _ = List.map (Item.mapSymbols φ ψ) _
  rw [List.map_filterMap]
  refine List.filterMap_congr rfl fun o _ => ?_
  rw [item_mapSymbols]
  cases δ.item P o with
  | none => rfl
  | some x =>
    simp only [Option.map_some]
    rw [Item.mapSymbols_subst, Item.mapSymbols_rename]

variable {φ ψ}

theorem solvable_mapSymbols_iff (hψ : Function.Injective ψ) :
    δ.Solvable (fun i => Clause.mapSymbols φ ψ (P i)) ↔ δ.Solvable P := by
  simp only [TranscendentalSyntax.Interaction.Solvable, equations_mapSymbols]
  exact ⟨fun ⟨_, hρ⟩ => ⟨_, solves_pull hψ hρ⟩, fun ⟨_, hρ⟩ => ⟨_, solves_mapSymbols hρ ψ⟩⟩

/-- **Acceptance along injective maps**: an interaction over the image of a programme is accepted
on `φ(R)` exactly when it is accepted on `R`. -/
theorem accepted_mapSymbols_iff (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    {R : Set S} :
    δ.Accepted (fun i => Clause.mapSymbols φ ψ (P i)) (· ∈ φ '' R) .closed ↔
      δ.Accepted P (· ∈ R) .closed := by
  have hmem : ∀ a : Literal S, (Literal.mapSymbols φ ψ a).symbol ∈ φ '' R ↔ a.symbol ∈ R :=
    fun a => hφ.mem_set_image
  constructor
  · intro h
    refine ⟨⟨h.admissible.nonempty, fun l hl => ?_, h.admissible.disjoint,
      h.admissible.connected⟩, (solvable_mapSymbols_iff δ hψ).1 h.solvable,
      fun o a ha hR => h.complete o (Literal.mapSymbols φ ψ a)
        (by rw [literal_mapSymbols, ha]; rfl) ((hmem a).2 hR)⟩
    obtain ⟨a', b', ha', hb', hR, hab⟩ := h.admissible.complementary l hl
    rw [literal_mapSymbols] at ha' hb'
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ha'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hb'
    exact ⟨a, b, ha, hb, (hmem a).1 hR, (Literal.complementary_mapSymbols_iff hφ hψ).1 hab⟩
  · intro h
    refine ⟨⟨h.admissible.nonempty, fun l hl => ?_, h.admissible.disjoint,
      h.admissible.connected⟩, (solvable_mapSymbols_iff δ hψ).2 h.solvable,
      fun o a' ha' hR => ?_⟩
    · obtain ⟨a, b, ha, hb, hR, hab⟩ := h.admissible.complementary l hl
      exact ⟨Literal.mapSymbols φ ψ a, Literal.mapSymbols φ ψ b,
        by rw [literal_mapSymbols, ha]; rfl, by rw [literal_mapSymbols, hb]; rfl, (hmem a).2 hR,
        (Literal.complementary_mapSymbols_iff hφ hψ).2 hab⟩
    · rw [literal_mapSymbols] at ha'
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ha'
      exact h.complete o a ha ((hmem a).1 hR)

/-- **The resolvent along injective maps** of the symbols of terms: the resolvent over the image
of a programme is a variant of the image of the resolvent. -/
theorem resolvent_mapSymbols_variant [DecidableEq S] [DecidableEq S'] (hψ : Function.Injective ψ)
    (hs : δ.Solvable P) :
    Clause.Variant (δ.resolvent (fun i => Clause.mapSymbols φ ψ (P i)))
      (Clause.mapSymbols φ ψ (δ.resolvent P)) := by
  obtain ⟨μ, hμ⟩ := TranscendentalSyntax.Interaction.solvable_iff_unifier.1 hs
  obtain ⟨μ', hμ'⟩ := TranscendentalSyntax.Interaction.solvable_iff_unifier.1
    ((solvable_mapSymbols_iff (φ := φ) δ hψ).2 hs)
  have hp : Principal (δ.equations (fun i => Clause.mapSymbols φ ψ (P i)))
      fun x => Term.mapSymbols ψ (μ x) := by
    rw [equations_mapSymbols]
    exact principal_mapSymbols hψ (TranscendentalSyntax.Interaction.unifier_principal hμ)
  rw [TranscendentalSyntax.Interaction.resolvent, hμ', Option.getD_some,
    TranscendentalSyntax.Interaction.resolvent, hμ, Option.getD_some,
    ← resolventWith_mapSymbols]
  exact TranscendentalSyntax.Interaction.resolventWith_variant
    (TranscendentalSyntax.Interaction.unifier_principal hμ') hp

end Interaction

/-! ## Execution along injective maps -/

namespace Programme

variable {S : Type u} {S' : Type v} {I : Type w}

/-- The image of a programme: each list mapped, the weights kept. -/
def mapSymbols (φ ψ : S → S') (P : Programme S I) : Programme S' I :=
  ⟨fun i => Clause.mapSymbols φ ψ (P.clause i), P.weight⟩

/-- **Execution commutes with injective maps of heads and of terms**, for programmes:
`(φP)_{φ(R)}` is the image of `P_R`. -/
theorem execution_mapSymbols [DecidableEq S] [DecidableEq S'] {φ ψ : S → S'}
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (P : Programme S I) (R : Set S) :
    (P.mapSymbols φ ψ).execution (φ '' R) =
      (P.execution R).pushforward (Configuration.mapSymbols φ ψ) := by
  funext D
  let g : Execution P.clause (· ∈ R) .closed ≃
      Execution (P.mapSymbols φ ψ).clause (· ∈ φ '' R) .closed :=
    Quotient.congr (Equiv.subtypeEquivRight fun δ =>
      (Interaction.accepted_mapSymbols_iff δ hφ hψ).symm) fun _ _ => Iff.rfl
  have hres : ∀ κ, (P.mapSymbols φ ψ).residual (φ '' R) (g κ) =
      (P.residual R κ).mapSymbols φ ψ := by
    intro κ
    induction κ using Quotient.inductionOn with
    | h δ =>
      refine (residual_mk (P := P.mapSymbols φ ψ)
        ((Interaction.accepted_mapSymbols_iff δ.1 hφ hψ).2 δ.2)).trans ?_
      refine Eq.trans ?_ (congrArg (Configuration.mapSymbols φ ψ) (residual_mk δ.2)).symm
      rw [Configuration.mapSymbols_mk]
      exact mk_eq_mk_of_clauseVariant
        (Interaction.resolvent_mapSymbols_variant δ.1 hψ δ.2.solvable)
  have hwt : ∀ κ, (P.mapSymbols φ ψ).classWeight (φ '' R) (g κ) = P.classWeight R κ := by
    intro κ
    induction κ using Quotient.inductionOn with
    | h δ =>
      exact (classWeight_mk (P := P.mapSymbols φ ψ)
        ((Interaction.accepted_mapSymbols_iff δ.1 hφ hψ).2 δ.2)).trans
          (classWeight_mk δ.2).symm
  let g' := g.subtypeEquiv (p := fun κ => (P.residual R κ).mapSymbols φ ψ = D)
    (q := fun κ => (P.mapSymbols φ ψ).residual (φ '' R) κ = D) fun κ => by rw [hres]
  calc (P.mapSymbols φ ψ).execution (φ '' R) D
      = ∑' κ : {κ // (P.mapSymbols φ ψ).residual (φ '' R) κ = D},
          (P.mapSymbols φ ψ).classWeight (φ '' R) κ := rfl
    _ = ∑' κ : {κ // (P.residual R κ).mapSymbols φ ψ = D},
          (P.mapSymbols φ ψ).classWeight (φ '' R) (g' κ) :=
        (g'.tsum_eq fun κ => (P.mapSymbols φ ψ).classWeight (φ '' R) κ.1).symm
    _ = ∑' κ : {κ // (P.residual R κ).mapSymbols φ ψ = D}, P.classWeight R κ :=
        tsum_congr fun κ => hwt κ.1
    _ = _ := tsum_fibre (P.residual R) (Configuration.mapSymbols φ ψ) (P.classWeight R) D

end Programme

namespace Series

variable {S : Type u} {S' : Type u}

/-- The image of the programme of a series presents the image of the series. -/
theorem programme_mapSymbols_presents (φ ψ : S → S') (σ : Series S) :
    (σ.programme.mapSymbols φ ψ).Presents (σ.pushforward (Configuration.mapSymbols φ ψ)) := by
  funext D
  show ∑' i : {E : Configuration S //
      Configuration.mk (Clause.mapSymbols φ ψ (Configuration.out E)) = D}, σ i =
    ∑' E : {E : Configuration S // E.mapSymbols φ ψ = D}, σ E
  have hpq : ∀ E : Configuration S,
      Configuration.mk (Clause.mapSymbols φ ψ (Configuration.out E)) = D ↔
        E.mapSymbols φ ψ = D := fun E => by
    rw [← Configuration.mapSymbols_mk, Configuration.mk_out]
  exact (Equiv.subtypeEquivRight hpq).tsum_eq fun E => σ E.1

/-- **Execution commutes with injective maps of heads and of terms** (Paper III at main
bf83d994, the paragraph on relabelling after Lemma 2.6 (LOG-006), for injective maps between
types of symbols, and for a map of the symbols inside terms too): `(φσ)_{φ(R)} = φ(σ_R)`, where
`φσ` maps heads along `φ` and the symbols inside terms along `ψ`. -/
theorem execution_mapSymbols [DecidableEq S] [DecidableEq S'] {φ ψ : S → S'}
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (σ : Series S) (R : Set S) :
    (σ.pushforward (Configuration.mapSymbols φ ψ)).execution (φ '' R) =
      (σ.execution R).pushforward (Configuration.mapSymbols φ ψ) := by
  rw [← (programme_mapSymbols_presents φ ψ σ).execution_eq,
    Programme.execution_mapSymbols hφ hψ]
  rfl

end Series

end Contraction.AtOne
