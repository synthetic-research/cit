import TranscendentalSyntaxMathlib.Lists.Observation.NormalForms

/-!
# The normal form of a finite flat point: uniqueness and minimisation

Theorem 4.8 "Normal form" (RES-026) of Paper IV (Resources), parts (3) and (4), read as
`indexed_normal_iff` reads parts (1) and (2). A finite flat point `u` is a finite
indexed family of terms `P : I → Term Symbol`, each a flow packed as one term, with weights
`a : I → ℝ≥0∞`. Its coefficient on the class of a term `s` up to variants is
`aggregate P a (representative s)`, its ground weights are `indexedZeta P a`, and its normal form
`N(u)` has the coefficients `indexedNormal P a`. A supply of new symbols (`FreshSupply`) stands
for the infinite set of symbols that parts (2) to (4) use.

* `normalWeights`: `N(u)` as a finite flat point, with an index for each class of the support of
  `P`; its coefficients are those of the normal form (`aggregate_normalWeights`).
* `indexedZeta_normalWeights` and `indexedNormal_normalWeights`, part (3), existence: `N(u)` has
  the weights of `u`, at every term and with no supply of new symbols, and its normal form is
  itself.
* `normal_unique`, part (3), uniqueness: a finite flat point `w` with the ground weights of `u`
  and `N(w) = w` is `N(u)`.
* `aggregate_eq_indexedNormal`, part (4): when `w` has the ground weights of `u`, every flow of
  `N(u)` is a flow of `w`, with the same weight; so `N(u)` minimises every measure that cannot
  grow when flows are deleted (`normal_minimises`).

Uses, from the core: `Term`, `GroundSemantics.GroundTerm`, `GroundBasis.FreshSupply`.

Uses, from this package: `Lists/Observation/NormalForms.lean` (`zeta`, `representative`,
`representative_variant`, `representative_idem`, `indexedZeta`, `aggregate`, `zeta_aggregate`,
`StrictMasked`, `normalWeight`, `normal_zeta`, `normalWeight_idem`, `representativeSupport`,
`mem_representativeSupport`, `representativeSupport_fixed`, `indexedNormal`,
`indexedNormal_variant`, `indexedNormal_on_extension`, `indexedNormal_absent`,
`indexed_normal_iff`).
-/

namespace Contraction
namespace QuantitativeZeta

open TranscendentalSyntax GroundBasis GroundSemantics
open scoped BigOperators ENNReal

universe u u' v
variable {Symbol : Type v} {I : Type u} {J : Type u'} [Fintype I] [Fintype J]

/-- The normal form `N(u)` as a finite flat point: an index for each class of the support of `P`,
the representative of the class as its term, and the normal coefficient as its weight. -/
noncomputable def normalWeights (P : I → Term Symbol) (a : I → ℝ≥0∞) :
    representativeSupport P → ℝ≥0∞ :=
  fun t => indexedNormal P a t.1

/-- The coefficients of the finite flat point `normalWeights P a` are the normal coefficients of
`P` and `a`. -/
theorem aggregate_normalWeights (P : I → Term Symbol) (a : I → ℝ≥0∞) (s : Term Symbol) :
    aggregate (fun t : representativeSupport P => t.1) (normalWeights P a) (representative s) =
      indexedNormal P a s := by
  classical
  unfold aggregate
  by_cases hs : representative s ∈ representativeSupport P
  · rw [Finset.sum_eq_single (⟨representative s, hs⟩ : representativeSupport P)]
    · exact indexedNormal_variant P a (representative_variant s)
    · rintro ⟨t, ht⟩ hmem hne
      exact (hne (Subtype.ext ((representativeSupport_fixed P t ht).symm.trans
        (Finset.mem_filter.mp hmem).2))).elim
    · intro hn
      exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, representative_idem s⟩)).elim
  · rw [indexedNormal_absent P a s hs]
    refine Finset.sum_eq_zero fun t hmem => absurd ?_ hs
    have he : representative t.1 = representative s := (Finset.mem_filter.mp hmem).2
    rw [← he, representativeSupport_fixed P t.1 t.2]
    exact t.2

/-- `normalWeight T b r` depends only on the values of `b` on `T` and at `r`. -/
theorem normalWeight_congr {T : Finset (Term Symbol)} {b c : Term Symbol → ℝ≥0∞}
    (hT : ∀ t ∈ T, b t = c t) {r : Term Symbol} (hr : b r = c r) :
    normalWeight T b r = normalWeight T c r := by
  classical
  have he : StrictMasked T b r ↔ StrictMasked T c r := by
    constructor
    · rintro ⟨t, ht, hrt, htr, hb⟩
      exact ⟨t, ht, hrt, htr, (hT t ht).symm.trans hb⟩
    · rintro ⟨t, ht, hrt, htr, hc⟩
      exact ⟨t, ht, hrt, htr, (hT t ht).trans hc⟩
  unfold normalWeight
  rw [he, hr]

/-- On the support of `P`, the coefficients of `normalWeights P a` are the normal weights. -/
theorem aggregate_normalWeights_of_mem (P : I → Term Symbol) (a : I → ℝ≥0∞) {t : Term Symbol}
    (ht : t ∈ representativeSupport P) :
    aggregate (fun t : representativeSupport P => t.1) (normalWeights P a) t =
      normalWeight (representativeSupport P) (aggregate P a) t := by
  rw [← representativeSupport_fixed P t ht]
  exact aggregate_normalWeights P a t

/-- **Theorem 4.8 (RES-026)**, part (3), existence, and part (1), its first clause: `N(u)` has the
weights of `u`, at every term, with no hypothesis on the symbols. -/
theorem indexedZeta_normalWeights (P : I → Term Symbol) (a : I → ℝ≥0∞) (x : Term Symbol) :
    indexedZeta (fun t : representativeSupport P => t.1) (normalWeights P a) x =
      indexedZeta P a x := by
  classical
  have hN : ∀ t : representativeSupport P, representative t.1 ∈ representativeSupport P := by
    intro t
    rw [representativeSupport_fixed P t.1 t.2]
    exact t.2
  rw [← zeta_aggregate (fun t : representativeSupport P => t.1) (normalWeights P a)
      (representativeSupport P) hN x,
    ← zeta_aggregate P a (representativeSupport P) (mem_representativeSupport P) x,
    ← normal_zeta (representativeSupport P) (aggregate P a) x]
  unfold zeta
  exact Finset.sum_congr rfl fun t ht =>
    aggregate_normalWeights_of_mem P a (Finset.mem_filter.mp ht).1

/-- **Theorem 4.8 (RES-026)**, part (3), existence: the normal form of `N(u)` is `N(u)`. -/
theorem indexedNormal_normalWeights (P : I → Term Symbol) (a : I → ℝ≥0∞) (s : Term Symbol) :
    indexedNormal (fun t : representativeSupport P => t.1) (normalWeights P a) s =
      aggregate (fun t : representativeSupport P => t.1) (normalWeights P a)
        (representative s) := by
  classical
  have hsub : representativeSupport (fun t : representativeSupport P => t.1) ⊆
      representativeSupport P := by
    intro r hr
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hr
    show representative t.1 ∈ representativeSupport P
    rw [representativeSupport_fixed P t.1 t.2]
    exact t.2
  rw [indexedNormal_on_extension (fun t : representativeSupport P => t.1) (normalWeights P a)
      (representativeSupport P) hsub, aggregate_normalWeights,
    normalWeight_congr (fun t ht => aggregate_normalWeights_of_mem P a ht)
      (r := representative s) (aggregate_normalWeights P a s),
    normalWeight_idem]
  rfl

/-- **Theorem 4.8 (RES-026)**, part (3), uniqueness: a finite flat point `w` with the ground
weights of `u` whose normal form is `w` itself is `N(u)`: its coefficients are the normal
coefficients of `u`. -/
theorem normal_unique (fresh : FreshSupply Symbol) (P : I → Term Symbol) (Q : J → Term Symbol)
    (a : I → ℝ≥0∞) (b : J → ℝ≥0∞)
    (h : ∀ x, GroundTerm x → indexedZeta Q b x = indexedZeta P a x)
    (hN : ∀ s, indexedNormal Q b s = aggregate Q b (representative s)) (s : Term Symbol) :
    aggregate Q b (representative s) = indexedNormal P a s :=
  (hN s).symm.trans ((indexed_normal_iff fresh Q P b a).mp h s)

/-- **Theorem 4.8 (RES-026)**, part (4), its first sentence: when `w` has the ground weights of
`u`, every flow of `N(u)` is a flow of `w`, with the same weight. -/
theorem aggregate_eq_indexedNormal (fresh : FreshSupply Symbol) (P : I → Term Symbol)
    (Q : J → Term Symbol) (a : I → ℝ≥0∞) (b : J → ℝ≥0∞)
    (h : ∀ x, GroundTerm x → indexedZeta Q b x = indexedZeta P a x) {s : Term Symbol}
    (hs : indexedNormal P a s ≠ 0) : aggregate Q b (representative s) = indexedNormal P a s := by
  classical
  rw [← (indexed_normal_iff fresh Q P b a).mp h s] at hs ⊢
  unfold indexedNormal normalWeight at hs ⊢
  by_cases hm : StrictMasked (representativeSupport Q) (aggregate Q b) (representative s)
  · rw [ite_eq_left hm] at hs
    exact absurd rfl hs
  · rw [ite_eq_right hm]

/-- **Theorem 4.8 (RES-026)**, part (4), its second sentence: among the finite flat points with the
ground weights of `u`, `N(u)` takes the least value of every measure `μ` of the coefficients that
cannot grow when classes are deleted. This is the paper's "does not increase when flows are
deleted", a flow being read as its class up to variants: `c` arises from `d` by deleting classes
when each coefficient of `c` is `0` or that of `d`. -/
theorem normal_minimises {α : Type*} [Preorder α] (μ : (Term Symbol → ℝ≥0∞) → α)
    (hμ : ∀ c d : Term Symbol → ℝ≥0∞, (∀ s, c s = 0 ∨ c s = d s) → μ c ≤ μ d)
    (fresh : FreshSupply Symbol) (P : I → Term Symbol) (Q : J → Term Symbol)
    (a : I → ℝ≥0∞) (b : J → ℝ≥0∞)
    (h : ∀ x, GroundTerm x → indexedZeta Q b x = indexedZeta P a x) :
    μ (indexedNormal P a) ≤ μ fun s => aggregate Q b (representative s) :=
  hμ _ _ fun s => (eq_or_ne (indexedNormal P a s) 0).imp_right fun hs =>
    (aggregate_eq_indexedNormal fresh P Q a b h hs).symm

end QuantitativeZeta
end Contraction
