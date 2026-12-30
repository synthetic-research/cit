import TranscendentalSyntaxMathlib.Lists.Observation.Focus
import Mathlib.Data.Set.Card

/-!
# The normal form of a finite flat point: uniqueness and minimisation

Theorem 4.8 "Normal form" (RES-026) of Paper IV (Resources), read as `indexed_normal_iff` reads
parts (1) and (2). A finite flat point `u` is a finite indexed family of terms
`P : I → Term Symbol`, each a flow packed as one term, with weights `a : I → ℝ≥0∞`. Its
coefficient on the class of a term `s` up to variants is `aggregate P a (representative s)`, and
two finite flat points are the same when their coefficients agree on every class. The
coefficient `u(∅)` of the empty configuration is not modelled: the ground weights ignore it, and
`N` drops it. The ground weights of `u` are `indexedZeta P a`, and its normal form `N(u)` has the
coefficients `indexedNormal P a`. A supply of new symbols (`FreshSupply`) stands for the infinite
set of symbols that parts (2) to (4) use.

`Lists/Observation/Focus.lean` presents `N(u)` as a finite flat point: an index for each class
with a nonzero normal coefficient (`normalSupport`), a flow of `u` in that class as its term
(`normalSource`), and the normal coefficient as its weight. It has the weights of `u` at every
term, with no supply of new symbols (`indexedZeta_normalSupport`).

* `aggregate_normalSupport` and `indexedNormal_normalSupport`, part (3), existence, with no
  supply: that finite flat point has the coefficients of `N(u)`, and its normal form is itself.
* `indexedZeta_eq_of_indexedNormal`, part (1), its second clause, with no supply: finite flat
  points with the same normal form have the same weights, at every term.
* `normal_unique`, part (3), uniqueness: a finite flat point `w` with the ground weights of `u`
  and `N(w) = w` is `N(u)`.
* `aggregate_eq_indexedNormal`, part (4): when `w` has the ground weights of `u`, every flow of
  `N(u)` is a flow of `w`, with the same weight; so `N(u)` minimises every measure that cannot
  grow when flows are deleted (`normal_minimises`), among them the number of flows
  (`flowNumber`, `flowNumber_normal_le`).

The paper proves parts (3) and (4) by part (4) of Theorem "Masking" of Paper I; here they follow
from part (2), `indexed_normal_iff`, and the definition of the normal form.

Uses, from the core: `Term`, `GroundSemantics.GroundTerm`, `GroundBasis.FreshSupply`.

Uses, from this package: `Lists/Observation/NormalForms.lean` (`zeta`, `representative`,
`representative_variant`, `indexedZeta`, `aggregate`, `zeta_aggregate`, `StrictMasked`,
`normalWeight`, `normal_zeta`, `normalWeight_idem`, `representativeSupport`,
`mem_representativeSupport`, `representativeSupport_fixed`, `indexedNormal`,
`indexedNormal_variant`, `indexedNormal_on_extension`, `indexedNormal_absent`,
`indexed_normal_iff`), `Lists/Observation/Focus.lean` (`normalSupport`, `mem_normalSupport`,
`normalSource`, `normalSource_rep`).
-/

namespace Contraction
namespace QuantitativeZeta

open TranscendentalSyntax GroundBasis GroundSemantics
open scoped BigOperators ENNReal

universe u u' v
variable {Symbol : Type v} {I : Type u} {J : Type u'} [Fintype I] [Fintype J]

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

/-- **Theorem 4.8 (RES-026)**, part (3), existence, with no supply of new symbols: the finite flat
point of `normalSupport`, with a flow of `u` for each class and the normal coefficient as its
weight, has the coefficients of `N(u)`. -/
theorem aggregate_normalSupport (P : I → Term Symbol) (a : I → ℝ≥0∞) (s : Term Symbol) :
    aggregate (fun t : normalSupport P a => P (normalSource P a t))
      (fun t => indexedNormal P a t.val) (representative s) = indexedNormal P a s := by
  classical
  unfold aggregate
  by_cases hs : representative s ∈ normalSupport P a
  · rw [Finset.sum_eq_single (⟨representative s, hs⟩ : normalSupport P a)]
    · exact indexedNormal_variant P a (representative_variant s)
    · intro t hmem hne
      exact (hne (Subtype.ext ((normalSource_rep P a t).symm.trans
        (Finset.mem_filter.mp hmem).2))).elim
    · intro hn
      exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, normalSource_rep P a _⟩)).elim
  · have h0 : indexedNormal P a s = 0 := by
      by_contra hne
      refine hs ((mem_normalSupport P a _).mpr ⟨?_, ?_⟩)
      · by_contra hm
        exact hne (indexedNormal_absent P a s hm)
      · rwa [indexedNormal_variant P a (representative_variant s)]
    rw [h0]
    refine Finset.sum_eq_zero fun t hmem => absurd ?_ hs
    rw [← (Finset.mem_filter.mp hmem).2, normalSource_rep]
    exact t.2

/-- **Theorem 4.8 (RES-026)**, part (3), existence, with no supply of new symbols: the normal form
of the finite flat point of `normalSupport` is itself. -/
theorem indexedNormal_normalSupport (P : I → Term Symbol) (a : I → ℝ≥0∞) (s : Term Symbol) :
    indexedNormal (fun t : normalSupport P a => P (normalSource P a t))
        (fun t => indexedNormal P a t.val) s =
      aggregate (fun t : normalSupport P a => P (normalSource P a t))
        (fun t => indexedNormal P a t.val) (representative s) := by
  classical
  have hsub : representativeSupport (fun t : normalSupport P a => P (normalSource P a t)) ⊆
      representativeSupport P := by
    intro r hr
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hr
    show representative (P (normalSource P a t)) ∈ representativeSupport P
    rw [normalSource_rep]
    exact ((mem_normalSupport P a t.val).mp t.2).1
  have hT : ∀ r ∈ representativeSupport P,
      aggregate (fun t : normalSupport P a => P (normalSource P a t))
        (fun t => indexedNormal P a t.val) r =
      normalWeight (representativeSupport P) (aggregate P a) r := by
    intro r hr
    rw [← representativeSupport_fixed P r hr]
    exact aggregate_normalSupport P a r
  rw [indexedNormal_on_extension (fun t : normalSupport P a => P (normalSource P a t))
      (fun t => indexedNormal P a t.val) (representativeSupport P) hsub,
    aggregate_normalSupport P a s,
    normalWeight_congr hT (r := representative s) (aggregate_normalSupport P a s),
    normalWeight_idem]
  rfl

/-- **Theorem 4.8 (RES-026)**, part (1), its second clause, with no supply of new symbols: finite
flat points with the same normal form have the same weights, at every term. -/
theorem indexedZeta_eq_of_indexedNormal (P : I → Term Symbol) (Q : J → Term Symbol)
    (a : I → ℝ≥0∞) (b : J → ℝ≥0∞) (h : ∀ s, indexedNormal P a s = indexedNormal Q b s)
    (x : Term Symbol) : indexedZeta P a x = indexedZeta Q b x := by
  classical
  have hP : representativeSupport P ⊆ representativeSupport P ∪ representativeSupport Q :=
    Finset.subset_union_left
  have hQ : representativeSupport Q ⊆ representativeSupport P ∪ representativeSupport Q :=
    Finset.subset_union_right
  rw [← zeta_aggregate P a (representativeSupport P ∪ representativeSupport Q)
      (fun i => hP (mem_representativeSupport P i)) x,
    ← zeta_aggregate Q b (representativeSupport P ∪ representativeSupport Q)
      (fun j => hQ (mem_representativeSupport Q j)) x,
    ← normal_zeta (representativeSupport P ∪ representativeSupport Q) (aggregate P a) x,
    ← normal_zeta (representativeSupport P ∪ representativeSupport Q) (aggregate Q b) x]
  unfold zeta
  refine Finset.sum_congr rfl fun t ht => ?_
  have hfix : representative t = t := by
    rcases Finset.mem_union.mp (Finset.mem_filter.mp ht).1 with hm | hm
    · exact representativeSupport_fixed P t hm
    · exact representativeSupport_fixed Q t hm
  rw [← hfix, ← indexedNormal_on_extension P a _ hP, ← indexedNormal_on_extension Q b _ hQ, h]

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

/-- The number of flows of a finite flat point, read on its coefficients `c`: the number of classes
up to variants with a nonzero coefficient, each counted once, by its representative. -/
noncomputable def flowNumber (c : Term Symbol → ℝ≥0∞) : ℕ∞ :=
  {s : Term Symbol | representative s = s ∧ c s ≠ 0}.encard

/-- **Theorem 4.8 (RES-026)**, part (4), for the number of flows: among the finite flat points with
the ground weights of `u`, `N(u)` has the fewest flows. -/
theorem flowNumber_normal_le (fresh : FreshSupply Symbol) (P : I → Term Symbol)
    (Q : J → Term Symbol) (a : I → ℝ≥0∞) (b : J → ℝ≥0∞)
    (h : ∀ x, GroundTerm x → indexedZeta Q b x = indexedZeta P a x) :
    flowNumber (indexedNormal P a) ≤ flowNumber fun s => aggregate Q b (representative s) :=
  normal_minimises flowNumber (fun _ _ hcd => Set.encard_le_encard fun s hs =>
    ⟨hs.1, fun hd => hs.2 ((hcd s).elim id fun he => he.trans hd)⟩) fresh P Q a b h

end QuantitativeZeta
end Contraction
