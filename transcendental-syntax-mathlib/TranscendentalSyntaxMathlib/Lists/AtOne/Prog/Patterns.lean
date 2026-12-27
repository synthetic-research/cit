import TranscendentalSyntaxMathlib.Lists.AtOne.Completeness
import TranscendentalSyntaxMathlib.Lists.AtOne.Series
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.RequiredLabels

/-!
# Patterns, the residual series and derivations

Paper I (Structure) at main 53df42cb, Section 6.3 (Full abstraction for weights): the relation
`X ≃^{H,cp}_μ Y`, Definition 6.19 (Patterns, STR-119) and the transform `û` of the paragraph
after it, for programmes whose clauses carry no groups.

* **Completion** (`requireAll_eq_self`, `union_requireAll`). `requireAll X` is Paper I's `X^cp`.
  A programme that requires every literal is its own completion, and `(X + W)^cp = X^cp + W`,
  written `W + X^cp`, with `W` first.
* **Equivalence of weights under completeness, at labelled lists** (`WeightsEquivCp`): a finer
  form of `X ≃^{H,cp}_μ Y`, at labelled lists up to variants that keep the labels. For every
  programme `W` free of `H` and any weights and degrees of `W`, `(X + W)^cp` and `(Y + W)^cp`
  have the same graded weighted execution on all symbols, at every degree and labelled clause.
  The relation itself, with the paper's coefficients, is `ConfigurationWeightsEquivCp`
  (`LabelledConfigurations.lean`), which this one implies.
* **Literals** (`ListOfLiterals`, `Configuration.OfLiterals`, `LiteralValues`). A list of
  literals, a configuration of literals, whose lists are lists of literals, and the hypothesis of
  Theorem 6.20 that the values of the residual programme `Z` are literals.
* **Patterns** (`Pattern`, `Pattern.clause`, `Pattern.programme`). A pattern is a degree `n ≥ 1`
  and a configuration `K` of literals. `Pat` has one index for each pattern, with a fixed list of
  `K` labelled by itself, and every literal required.
* **The residual series** (`residualSeries`): `u_Z(n, K)`, the weights of the classes of `X^cp`
  on `H` of degree `n` whose residual has values of configuration `K`.
* **Derivations** (`Pattern.Derivation`, `Derivation.sources`, `Derivation.coef`): the classes of
  interactions over `Pat`, admissible on all symbols, connected and solvable, with at least one
  link, of degree `n`, whose plain residual is a variant of `K`. Their sources are nonempty
  (`Derivation.sources_ne_zero`), and their coefficients `1/|Aut(Δ)|` lie in `(0, ∞)`
  (`Derivation.coef_pos`, `Derivation.coef_lt_top`).
* **The transform** (`Pattern.transform`): `û(p)`, the weight of `p` plus the weights of its
  derivations. The weight of a derivation is its groupoid weight over `Pat_u`, its coefficient
  times the product of `u` over its sources (`Derivation.groupoidWeight_eq_coef_mul`).

Readings of the paper's statements:
* The programmes are the core's labelled programmes, families of labelled clauses on a type of
  indices whose groups are trivial, with weights and degrees on the indices. All types of
  indices lie in the universe of the symbols, so `W` ranges over the programmes whose indices lie
  there: the paper's "every programme `W`", read in one universe.
* In `WeightsEquivCp`, "free of `H`" is the core's `Programme.Avoids`, and the weights and degrees
  of `W` are any functions to `[0, ∞]` and `ℕ`. The coefficients are those of
  `gradedWeightedExecution`, at every labelled clause up to variants that keep the labels
  (`LabelledClause.Variant`). These are finer than the paper's classes of `Rc`, whose isomorphisms
  also rename labels, and agreement of the finer coefficients implies agreement of the paper's,
  by summing over the classes of `Rc`.
* `Z`, the paper's skeletal presentation of `X^cp_H`, is the core's hiding `Programme.hide` of
  `requireAll X` on `H`: one index for each class, with the residual of its representative.
* `Pat_u` is `Pattern.programme`, with the weight `u` and the degree `Pattern.degree` given to its
  indices. The list of a pattern is a fixed list of its configuration (`Configuration.out`).
* The residual series is the coefficient of `μ(Z^v)` at `z^n K`, with `K` labelled by itself,
  read in `Rc`: a list labelled by itself is isomorphic in `Rc` to `K` labelled by itself exactly
  when its values are a variant of `K`, so the coefficient is the sum of the weights `μ(δ_c)` of
  the classes `c` of degree `n` whose residual has values of configuration `K`.
* A derivation is a class of the core's execution of the lists of the patterns on all symbols
  with no completion (`Completion.all`), whose acceptance is admissibility on all symbols, with
  connectedness, and solvability: the paper's conditions. Its plain residual is the core's
  resolvent, and "a variant of `K`" says that its configuration is `K`. The order of the
  patterns and the substitution of derivations are not stated here.

Core declarations used: `Programme`, `Programme.ext`, `Programme.requirement`, `Programme.union`,
`Programme.Avoids`, `Programme.hide`, `Programme.values`, `ProgrammeExecution`, `LabelledClause`,
`Clause`, `Item.literal`, `Item.rename`, `Interaction`, `Interaction.links`,
`Interaction.instances`, `Interaction.Admissible.nonempty`, `Execution`, `Execution.rep`,
`Execution.rep_accepted`, `Execution.resolvent`, `Completion.all`. Package declarations used:
`requireAll`, `gradedWeightedExecution`, `hiddenWeight`, `classDegree`, `interactionDegree`,
`interactionWeight`, `groupoidWeight`, `InstanceIso.autCard`, `InstanceIso.autCard_pos`,
`Configuration`, `Configuration.mk`, `Configuration.out`, `Configuration.mk_out`, `Variant`,
`Variant.symm`, `AtOne.closedEmbed`, `AtOne.closedEmbed_values`.
-/

namespace Contraction

open TranscendentalSyntax
open scoped ENNReal

universe u

variable {Symbol : Type u}

/-! ## Completion -/

section Completion

variable {ι κ : Type u}

/-- A programme that requires every literal is its own completion. -/
theorem requireAll_eq_self {X : Programme ι Symbol} (h : ∀ a, X.requirement a) :
    requireAll X = X :=
  Programme.ext rfl (funext fun a => propext (iff_of_true trivial (h a)))

/-- **`(X + W)^cp = X^cp + W`** (Paper I, Section 6.3), with `W` first: the completion of a
union is the union with the completion. -/
theorem union_requireAll (W : Programme κ Symbol) (X : Programme ι Symbol) :
    W.union (requireAll X) = requireAll (W.union X) :=
  Programme.ext rfl (funext fun _ => propext (iff_of_true (Or.inr trivial) trivial))

end Completion

/-! ## Lists and configurations of literals -/

/-- A list *of literals*: each of its items is a literal. -/
def ListOfLiterals (L : Clause Symbol) : Prop :=
  ∀ x ∈ L, ∃ a, x = Item.literal a

/-- A variant of a list of literals is a list of literals. -/
theorem listOfLiterals_of_variant {L L' : Clause Symbol} (h : Variant L L')
    (hL : ListOfLiterals L) : ListOfLiterals L' := by
  obtain ⟨σ, hσ⟩ := h
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hσ.symm.subset hx)
  obtain ⟨a, rfl⟩ := hL y hy
  exact ⟨_, rfl⟩

/-- A configuration *of literals* (Paper I, Definition 6.19): its lists are lists of
literals. -/
def Configuration.OfLiterals (C : Configuration Symbol) : Prop :=
  Quotient.liftOn C ListOfLiterals fun _ _ h =>
    propext ⟨listOfLiterals_of_variant h, listOfLiterals_of_variant (Variant.symm h)⟩

/-- The configuration of a list is one of literals exactly when the list is one of literals. -/
@[simp] theorem Configuration.ofLiterals_mk {L : Clause Symbol} :
    (Configuration.mk L).OfLiterals ↔ ListOfLiterals L :=
  Iff.rfl

/-- The fixed list of a configuration of literals is a list of literals. -/
theorem Configuration.OfLiterals.out {C : Configuration Symbol} (h : C.OfLiterals) :
    ListOfLiterals C.out := by
  rw [← Configuration.ofLiterals_mk, Configuration.mk_out]
  exact h

/-! ## Weights under completeness, and literal values -/

section Programmes

variable [DecidableEq Symbol] {ι : Type u}

/-- **Equivalence of weights under completeness, at labelled lists** (Paper I, Section 6.3): a
finer form of `X ≃^{H,cp}_μ Y`, at labelled lists up to variants that keep the labels. For every
programme `W` free of `H`, with any weights and degrees, `(X + W)^cp` and `(Y + W)^cp` have the
same graded weighted execution on all symbols, at every degree and labelled clause. -/
def WeightsEquivCp {ι' : Type u} (X : Programme ι Symbol) (wX : ι → ℝ≥0∞) (nX : ι → ℕ)
    (Y : Programme ι' Symbol) (wY : ι' → ℝ≥0∞) (nY : ι' → ℕ) (H : Symbol → Prop) : Prop :=
  ∀ (κ : Type u) (W : Programme κ Symbol), W.Avoids H → ∀ (wW : κ → ℝ≥0∞) (nW : κ → ℕ)
    (n : ℕ) (R : LabelledClause Symbol),
    gradedWeightedExecution (W.union (requireAll X)) (Sum.elim wW wX) (Sum.elim nW nX)
        (fun _ => True) n R =
      gradedWeightedExecution (W.union (requireAll Y)) (Sum.elim wW wY) (Sum.elim nW nY)
        (fun _ => True) n R

/-- **The values of the residual programme are literals** (Paper I, Theorem 6.20): every value
of `Z`, the hiding of `X^cp` on `H`, is a literal. -/
def LiteralValues (X : Programme ι Symbol) (H : Symbol → Prop) : Prop :=
  ∀ c, ListOfLiterals (((requireAll X).hide H).values c)

end Programmes

/-! ## Patterns -/

/-- A *pattern* (Paper I, Definition 6.19): a degree `n ≥ 1` and a configuration `K` of
literals. -/
@[ext]
structure Pattern (Symbol : Type u) where
  /-- The degree `n`. -/
  degree : ℕ
  /-- The configuration `K`. -/
  config : Configuration Symbol
  /-- The degree is at least `1`. -/
  one_le_degree : 1 ≤ degree
  /-- The configuration is one of literals. -/
  ofLiterals : config.OfLiterals

namespace Pattern

/-- The list of a pattern: a fixed list of its configuration. -/
noncomputable def clause (p : Pattern Symbol) : Clause Symbol :=
  p.config.out

/-- The list of a pattern is a list of literals. -/
theorem listOfLiterals_clause (p : Pattern Symbol) : ListOfLiterals p.clause :=
  p.ofLiterals.out

variable (Symbol) in
/-- **The programme `Pat`** (Paper I, Definition 6.19): one index for each pattern, with its list
labelled by itself, and every literal required. The weight `u` and the degree `n` of `Pat_u` are
the weights and degrees given to its indices, `u` and `Pattern.degree`. -/
noncomputable def programme : Programme (Pattern Symbol) Symbol :=
  AtOne.closedEmbed Pattern.clause

/-- The values of `Pat` are the lists of the patterns. -/
theorem values_programme : (programme Symbol).values = Pattern.clause :=
  AtOne.closedEmbed_values _

end Pattern

/-! ## The residual series -/

section ResidualSeries

variable [DecidableEq Symbol] {ι : Type u}

/-- **The residual series** `u_Z` (Paper I, Definition 6.19): at a pattern `(n, K)`, the sum of
the weights `μ(δ_c)` of the classes `c` of `X^cp` on `H` of degree `n` whose residual has values
of configuration `K`, the coefficient of `μ(Z^v)` at `z^n K`. -/
noncomputable def residualSeries (X : Programme ι Symbol) (wX : ι → ℝ≥0∞) (nX : ι → ℕ)
    (H : Symbol → Prop) (p : Pattern Symbol) : ℝ≥0∞ :=
  ∑' c : {c : ProgrammeExecution (requireAll X) H //
      classDegree (requireAll X) H nX c = p.degree ∧
        Configuration.mk (((requireAll X).hide H).values c) = p.config},
    hiddenWeight (requireAll X) wX H c.1

end ResidualSeries

/-! ## Derivations and the transform -/

namespace Pattern

variable [DecidableEq Symbol]

/-- The *derivations* of a pattern `(n, K)` (Paper I, Definition 6.19): the classes of
interactions over `Pat` with at least one link, admissible on all symbols, connected and
solvable, of degree `n`, whose plain residual is a variant of `K`. They are classes of the core's
execution of the lists of the patterns on all symbols, with no completion. -/
def Derivation (p : Pattern Symbol) : Type u :=
  {d : Execution (Pattern.clause (Symbol := Symbol)) (fun _ => True) .all //
    (Execution.rep _ _ _ d).links ≠ [] ∧
      interactionDegree Pattern.degree (Execution.rep _ _ _ d) = p.degree ∧
      Configuration.mk (Execution.resolvent _ _ _ d) = p.config}

namespace Derivation

variable {p : Pattern Symbol}

/-- The interaction `Δ` that represents a derivation. -/
noncomputable def interaction (d : p.Derivation) : Interaction (Pattern Symbol) :=
  Execution.rep _ _ _ d.1

/-- The *sources* of a derivation: the patterns of its instances. -/
noncomputable def sources (d : p.Derivation) : Multiset (Pattern Symbol) :=
  d.interaction.instances

/-- The *coefficient* of a derivation, `1/|Aut(Δ)|`. -/
noncomputable def coef (d : p.Derivation) : ℝ≥0∞ :=
  ((InstanceIso.autCard d.interaction : ℕ) : ℝ≥0∞)⁻¹

/-- A derivation has sources: its interaction, admissible, has an instance. -/
theorem sources_ne_zero (d : p.Derivation) : d.sources ≠ 0 := by
  rw [sources, Ne, Multiset.coe_eq_zero]
  exact (Execution.rep_accepted _ _ _ d.1).admissible.nonempty

/-- The coefficient of a derivation is positive. -/
theorem coef_pos (d : p.Derivation) : 0 < d.coef :=
  ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)

/-- The coefficient of a derivation is finite. -/
theorem coef_lt_top (d : p.Derivation) : d.coef < ∞ :=
  ENNReal.inv_lt_top.2 (Nat.cast_pos.2 (InstanceIso.autCard_pos _))

/-- **The weight of a derivation** (Paper I, Section 6.3): `w_u(d) = w(Δ)/|Aut(Δ)|`, the
groupoid weight of `Δ` over `Pat_u`, is its coefficient times the product of `u` over its
sources. -/
theorem groupoidWeight_eq_coef_mul (u : Pattern Symbol → ℝ≥0∞) (d : p.Derivation) :
    groupoidWeight u d.interaction = d.coef * (d.sources.map u).prod := by
  rw [groupoidWeight, interactionWeight, ENNReal.div_eq_inv_mul, coef, sources,
    Multiset.map_coe, Multiset.prod_coe]

end Derivation

/-- **The transform** `û` (Paper I, Section 6.3): at a pattern `p`, the weight `u(p)` plus the
weights of all the derivations of `p`. -/
noncomputable def transform (u : Pattern Symbol → ℝ≥0∞) (p : Pattern Symbol) : ℝ≥0∞ :=
  u p + ∑' d : p.Derivation, groupoidWeight u d.interaction

end Pattern

end Contraction
