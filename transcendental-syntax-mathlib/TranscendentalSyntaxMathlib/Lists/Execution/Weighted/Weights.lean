import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Automorphisms
import TranscendentalSyntax.Execution.Labelled.Enriched

/-!
# Weights and the weighted execution

The first paper at f4bcd4dd, Definition 6.26, items 1 and 2 (weighted objects and executions), on
the core's enriched objects (`TranscendentalSyntax.EnrichedObject`, the first paper's
Definition 6.1) and their executions (`TranscendentalSyntax.EnrichedExecution`, its
Definition 6.2: the classes `Cl_B(X)`, each read on the representative the execution fixes,
`EnrichedExecution.rep`, with the residual `EnrichedExecution.residual`).

* **Weights.** A weighted enriched object is an enriched object `X` indexed by `ι` with a weight
  `w i ∈ [0, ∞]` for each index, `w : ι → ℝ≥0∞`; in `ℝ≥0∞`, `0 · ∞ = 0`. The weights are kept
  beside the object. The combination `W.union X` (the paper's `X + W`, indexed by `κ ⊕ ι`) puts
  the weights side by side, `Sum.elim wW wX`.
* **The weight of an interaction** (`interactionWeight`): `w(δ)`, the product of the weights of
  the indices of its instances. **Its groupoid weight** (`groupoidWeight`):
  `μ(δ) = w(δ) / |Aut δ|`, where `|Aut δ|` counts the isomorphisms of `δ` onto itself, those of
  the first paper's Definition 2.6 taken on the instances (the package's `InstanceIso.autCard`).
  Isomorphisms keep indices, so isomorphic interactions have the same weight and the same
  groupoid weight (`interactionWeight_eq`, `groupoidWeight_eq`,
  `groupoidWeight_eq_of_isomorphic`); the groupoid weight of the representative of a class is
  that of every accepted interaction in the class (`groupoidWeight_rep_mk`).
* **The weighted execution** (item 1, `weightedExecution`): at a labelled clause `R`, the sum in
  `[0, ∞]`, over the classes `κ ∈ Cl_B(X)` whose residual is a variant of `R`, of the groupoid
  weights `μ(δ_κ)` of their representatives. It depends on `R` only up to variants
  (`weightedExecution_congr`). It is a `tsum` over the classes with such a residual, which is the
  `tsum` over all classes of the indicator of that set (`weightedExecution_eq_tsum`).
* **The weighted hiding** (item 2): the core's hiding `X.hide A`, which has the clause `res_κ` at
  each class `κ ∈ Cl_A(X)`, with the weight `μ(δ_κ)` at `κ` (`hiddenWeight`).

Item 3 of Definition 6.26 (equality in weight and contextual equality in weight) is not
formalised: Theorem 6.27, in `TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Adequacy`, does not use it.
-/

namespace Contraction

open TranscendentalSyntax
open scoped ENNReal

universe u v

namespace InstanceIso

variable {ι : Type u} {δ δ' : TranscendentalSyntax.Interaction ι}

/-- An isomorphism on the instances keeps the product of any function of the indices of the
instances: it permutes the instances and keeps their indices. -/
theorem prod_map_instances {M : Type*} [CommMonoid M] (f : InstanceIso δ δ') (g : ι → M) :
    (δ'.instances.map g).prod = (δ.instances.map g).prod := by
  rw [← Fin.prod_univ_fun_getElem, ← Fin.prod_univ_fun_getElem]
  refine (Fintype.prod_equiv f.toEquiv _ _ fun n => ?_).symm
  have := f.index_eq n
  simp only [Fin.getElem_fin] at this
  rw [this]

end InstanceIso

section Weights

variable {ι : Type u}

/-- **The weight of an interaction**, `w(δ)` of Definition 6.26: the product of the weights of the
indices of its instances. -/
noncomputable def interactionWeight (w : ι → ℝ≥0∞) (δ : TranscendentalSyntax.Interaction ι) :
    ℝ≥0∞ :=
  (δ.instances.map w).prod

/-- **The groupoid weight of an interaction**, `μ(δ) = w(δ) / |Aut δ|` of Definition 6.26: its
weight divided by the number of its automorphisms. -/
noncomputable def groupoidWeight (w : ι → ℝ≥0∞) (δ : TranscendentalSyntax.Interaction ι) :
    ℝ≥0∞ :=
  interactionWeight w δ / InstanceIso.autCard δ

variable {w : ι → ℝ≥0∞} {δ δ' : TranscendentalSyntax.Interaction ι}

/-- Isomorphic interactions have the same weight. -/
theorem interactionWeight_eq (f : InstanceIso δ δ') :
    interactionWeight w δ' = interactionWeight w δ :=
  f.prod_map_instances w

/-- Isomorphic interactions have the same groupoid weight. -/
theorem groupoidWeight_eq (f : InstanceIso δ δ') : groupoidWeight w δ' = groupoidWeight w δ := by
  rw [groupoidWeight, groupoidWeight, interactionWeight_eq f, f.autCard_eq]

/-- The same, for the core's isomorphisms, when the links of both interactions join instances. -/
theorem groupoidWeight_eq_of_isomorphic (hδ : LinksAtInstances δ) (hδ' : LinksAtInstances δ')
    (h : TranscendentalSyntax.Interaction.Isomorphic δ δ') :
    groupoidWeight w δ' = groupoidWeight w δ := by
  obtain ⟨f⟩ := (isomorphic_iff_nonempty_instanceIso hδ hδ').1 h
  exact groupoidWeight_eq f

end Weights

section Executions

variable {Symbol : Type v} [DecidableEq Symbol] {ι : Type u}

/-- **The weighted execution** of a weighted enriched object (Definition 6.26, item 1): at a
labelled clause `R`, the sum in `[0, ∞]` of the groupoid weights of the representatives of the
classes `κ ∈ Cl_B(X)` whose residual is a variant of `R`. -/
noncomputable def weightedExecution (X : EnrichedObject ι Symbol) (w : ι → ℝ≥0∞)
    (B : Symbol → Prop) (R : LabelledClause Symbol) : ℝ≥0∞ :=
  ∑' κ : {κ : EnrichedExecution X B //
      LabelledClause.Variant (EnrichedExecution.residual X B κ) R},
    groupoidWeight w (EnrichedExecution.rep X B κ)

/-- **The weighted execution depends on the labelled clause only up to variants** (Definition
6.26, item 1). -/
theorem weightedExecution_congr (X : EnrichedObject ι Symbol) (w : ι → ℝ≥0∞)
    (B : Symbol → Prop) {R R' : LabelledClause Symbol} (h : LabelledClause.Variant R R') :
    weightedExecution X w B R = weightedExecution X w B R' :=
  (Equiv.subtypeEquivRight
    (p := fun κ => LabelledClause.Variant (EnrichedExecution.residual X B κ) R)
    (q := fun κ => LabelledClause.Variant (EnrichedExecution.residual X B κ) R')
    fun _ => ⟨fun hκ => hκ.trans h, fun hκ => hκ.trans h.symm⟩).tsum_eq
      (fun κ => groupoidWeight w (EnrichedExecution.rep X B κ.1))

/-- The weighted execution as a sum over all classes, of the indicator of the classes whose
residual is a variant of `R`. -/
theorem weightedExecution_eq_tsum (X : EnrichedObject ι Symbol) (w : ι → ℝ≥0∞)
    (B : Symbol → Prop) (R : LabelledClause Symbol) :
    weightedExecution X w B R = ∑' κ, {κ | LabelledClause.Variant
      (EnrichedExecution.residual X B κ) R}.indicator
        (fun κ => groupoidWeight w (EnrichedExecution.rep X B κ)) κ :=
  tsum_subtype {κ | LabelledClause.Variant (EnrichedExecution.residual X B κ) R}
    (fun κ => groupoidWeight w (EnrichedExecution.rep X B κ))

omit [DecidableEq Symbol] in
/-- The groupoid weight of the representative of a class is that of every accepted interaction in
the class. -/
theorem groupoidWeight_rep_mk (X : EnrichedObject ι Symbol) (w : ι → ℝ≥0∞) (A : Symbol → Prop)
    {δ : TranscendentalSyntax.Interaction ι} (h : X.Accepted A δ) :
    groupoidWeight w (EnrichedExecution.rep X A (EnrichedExecution.mk X A δ h)) =
      groupoidWeight w δ :=
  groupoidWeight_eq_of_isomorphic (linksAtInstances_of_admissible h.admissible)
    (linksAtInstances_of_admissible (EnrichedExecution.rep_accepted X A _).admissible)
    (EnrichedExecution.isomorphic_rep X A δ h)

omit [DecidableEq Symbol] in
/-- **The weights of the weighted hiding** (Definition 6.26, item 2): the hiding `X.hide A` has
the clause `res_κ` at each class `κ ∈ Cl_A(X)`, and the weight `μ(δ_κ)` there. -/
noncomputable def hiddenWeight (X : EnrichedObject ι Symbol) (w : ι → ℝ≥0∞) (A : Symbol → Prop) :
    EnrichedExecution X A → ℝ≥0∞ :=
  fun κ => groupoidWeight w (EnrichedExecution.rep X A κ)

end Executions

end Contraction
