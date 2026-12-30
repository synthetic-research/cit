import TranscendentalSyntaxMathlib.Lists.Observation.Focus
import TranscendentalSyntaxMathlib.Lists.Observation.NormalFormUniqueness

/-!
# Rank at a focus: the points that attain it and the measures of their flows

Theorem 4.53 "Rank at a focus" (RES-041) of Paper IV (Resources), at the foci `F_fin`, `F_GoI`
and `F_1` (`ScalarFocus`): the points that parts (1) to (3) name, and part (4). A finite flat
point `u` is a finite indexed family of flows `P : I → GroundProbe.Pair Symbol`, each packed as
one term (`pack`), with weights `w : I → ℝ≥0∞` and the scalar `p` of the empty configuration.
Two finite flat points have the same closure at a focus when `FocusEquivalent` holds. The set of
the flows of a point is `flowSet`: its classes up to variants with a nonzero coefficient, each
by its representative.

The point that each part names has the flows of `u`, new weights (`focusWeights`) and the scalar
`p`:
* part (1), the regimes with the monoid `[0, ∞]`: `N(u)` (`normalWeights`), whose masked flows,
  the proper instances of a flow of `u` of weight `∞`, get the weight `0`; it has the
  coefficients of `N(u)` and the normal form of `u` (`aggregate_normalWeights`);
* part (2), the regime with the Booleans: the maximal flows of `u` with their weights
  (`maximalWeights`); its flows are the maximal flows of `u` (`flowSet_maximalWeights`, with
  `mem_positiveRepresentatives_iff_flowSet`), and it has the ground support of `u`
  (`maximalWeights_support`);
* part (3), the regimes with the trivial monoid: no flow.

* `focusWeights_equivalent`: that point has the closure of `u` at the focus.
* `flowSet_focusWeights_subset`: every finite flat point with the closure of `u` has the flows of
  that point among its flows. The proof is the paper's. In the regimes of part (1) the normal
  forms agree (`aggregate_eq_of_indexedNormal`). In that of part (2) the ground supports agree,
  so the normal forms of the two points with their nonzero weights raised to `∞` agree
  (`indexedNormal_inflate_of_support`), and the flows of that normal form of `u` are its maximal
  flows (`inflated_normalSupport_maximal`).
* `focus_minimises`, part (4): so the set of the flows of that point takes the least value of
  every measure of sets of flows that does not increase when flows are deleted, among the finite
  flat points with the closure of `u`.

A supply of new symbols (`FreshSupply`) stands for the infinite set of symbols of the theorem.

Uses, from the core: `Term`, `GroundSemantics.GroundTerm`, `GroundBasis.FreshSupply`,
`GroundBasis.Instance` with `trans`, `GroundBasis.Maximal`, `GroundBasis.maximal_above`,
`GroundProbe.Pair`, `GroundBasis.pack`.

Uses, from this package: `Lists/Observation/NormalForms.lean` (`representative`,
`representative_idem`, `representative_variant`, `indexedZeta`, `aggregate`, `StrictMasked`,
`normalWeight`, `normalWeight_idem`, `representativeSupport`, `representativeSupport_fixed`,
`indexedNormal`), `Lists/Observation/Focus.lean` (`ScalarFocus`, `FocusEquivalent`,
`finite_focus_all_iff`, `goi_focus_iff`, `unit_focus_all_iff`, `unit_focus_below_one_iff`,
`unit_focus_at_one_iff`, `mem_normalSupport`, `normalWeight_congr`,
`indexedNormal_inflate_of_support`, `positiveRepresentatives`, `mem_positiveRepresentatives`,
`aggregate_inflate_zero`, `inflated_normalSupport_maximal`),
`Lists/Observation/NormalFormUniqueness.lean` (`aggregate_eq_of_indexedNormal`).
-/

namespace Contraction
namespace QuantitativeZeta

open TranscendentalSyntax GroundBasis GroundSemantics
open scoped ENNReal

universe u v
variable {Symbol : Type v} {I J : Type u} [Fintype I] [Fintype J]

/-- The set of the flows of the finite flat point `(P, w)`: its classes up to variants with a
nonzero coefficient, each by its representative. `flowNumber` of its coefficients counts them. -/
def flowSet (P : I → Term Symbol) (w : I → ℝ≥0∞) : Set (Term Symbol) :=
  {s | representative s = s ∧ aggregate P w s ≠ 0}

/-- The flows of `u` are the representatives of its terms with a nonzero weight, the
`positiveRepresentatives` of which Focus.lean takes the maximal elements. -/
theorem mem_positiveRepresentatives_iff_flowSet (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : Term Symbol) : s ∈ positiveRepresentatives P w ↔ s ∈ flowSet P w := by
  classical
  rw [mem_positiveRepresentatives]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨representative_idem (P i), fun hz => hi ?_⟩
    unfold aggregate at hz
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => zero_le).mp hz i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  · rintro ⟨-, hz⟩
    unfold aggregate at hz
    obtain ⟨i, hi, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact ⟨i, hw, (Finset.mem_filter.mp hi).2⟩

/-- The point `N(u)` of Definition 4.7, on the flows of `u`: the weight `0` on each masked flow,
a proper instance of a flow of `u` of weight `∞`, and the weight of `u` elsewhere. -/
noncomputable def normalWeights (P : I → Term Symbol) (w : I → ℝ≥0∞) (i : I) : ℝ≥0∞ := by
  classical
  exact if StrictMasked (representativeSupport P) (aggregate P w) (representative (P i)) then 0
    else w i

/-- `normalWeights` has the coefficients of `N(u)` (`indexedNormal`), so the normal form of `u`.
-/
theorem aggregate_normalWeights (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    (∀ s, aggregate P (normalWeights P w) (representative s) = indexedNormal P w s) ∧
      ∀ s, indexedNormal P (normalWeights P w) s = indexedNormal P w s := by
  classical
  have hc (s : Term Symbol) :
      aggregate P (normalWeights P w) (representative s) = indexedNormal P w s := by
    unfold indexedNormal normalWeight
    by_cases hm : StrictMasked (representativeSupport P) (aggregate P w) (representative s)
    · rw [ite_eq_left hm]
      unfold aggregate
      refine Finset.sum_eq_zero fun i hi => ?_
      unfold normalWeights
      rw [(Finset.mem_filter.mp hi).2, ite_eq_left hm]
    · rw [ite_eq_right hm]
      unfold aggregate
      refine Finset.sum_congr rfl fun i hi => ?_
      unfold normalWeights
      rw [(Finset.mem_filter.mp hi).2, ite_eq_right hm]
  refine ⟨hc, fun s => ?_⟩
  have hT : ∀ t ∈ representativeSupport P, aggregate P (normalWeights P w) t =
      normalWeight (representativeSupport P) (aggregate P w) t := by
    intro t ht
    rw [← representativeSupport_fixed P t ht]
    exact hc t
  unfold indexedNormal
  rw [normalWeight_congr hT (r := representative s) (hc s), normalWeight_idem]

/-- The maximal flows of `u` with their weights, as Theorem 4.53(2) names them: the weight `0`
on each flow that is not maximal among the flows of `u`, and the weight of `u` elsewhere. -/
noncomputable def maximalWeights (P : I → Term Symbol) (w : I → ℝ≥0∞) (i : I) : ℝ≥0∞ := by
  classical
  exact if Maximal (positiveRepresentatives P w).toList (representative (P i)) then w i else 0

/-- The flows of `maximalWeights` are the maximal flows of `u`. -/
theorem flowSet_maximalWeights (P : I → Term Symbol) (w : I → ℝ≥0∞) (s : Term Symbol) :
    s ∈ flowSet P (maximalWeights P w) ↔ Maximal (positiveRepresentatives P w).toList s := by
  classical
  constructor
  · rintro ⟨-, hz⟩
    unfold aggregate at hz
    obtain ⟨i, hi, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have hm : Maximal (positiveRepresentatives P w).toList (representative (P i)) := by
      by_contra hm
      unfold maximalWeights at hw
      exact hw (ite_eq_right hm)
    rwa [(Finset.mem_filter.mp hi).2] at hm
  · intro hm
    obtain ⟨i, hi, hrep⟩ := (mem_positiveRepresentatives P w s).mp (Finset.mem_toList.mp hm.1)
    refine ⟨by rw [← hrep, representative_idem], fun hz => hi ?_⟩
    unfold aggregate at hz
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => zero_le).mp hz i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep⟩)
    unfold maximalWeights at h0
    rwa [hrep, ite_eq_left hm] at h0

/-- `maximalWeights` has the ground support of `u`, since every flow of `u` lies below a maximal
one. -/
theorem maximalWeights_support (P : I → Term Symbol) (w : I → ℝ≥0∞) (x : Term Symbol) :
    indexedZeta P w x = 0 ↔ indexedZeta P (maximalWeights P w) x = 0 := by
  classical
  unfold indexedZeta
  constructor
  · intro h
    refine Finset.sum_eq_zero fun i hi => ?_
    unfold maximalWeights
    by_cases hm : Maximal (positiveRepresentatives P w).toList (representative (P i))
    · rw [ite_eq_left hm]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => zero_le).mp h i hi
    · exact ite_eq_right hm
  · intro h
    refine Finset.sum_eq_zero fun i hi => ?_
    by_contra hw
    obtain ⟨m, hm, him⟩ := maximal_above (positiveRepresentatives P w).toList
      (representative (P i))
      (Finset.mem_toList.mpr ((mem_positiveRepresentatives P w _).mpr ⟨i, hw, rfl⟩))
    obtain ⟨j, hj, rfl⟩ := (mem_positiveRepresentatives P w m).mp (Finset.mem_toList.mp hm.1)
    have hx : Instance x (P j) :=
      (((Finset.mem_filter.mp hi).2.trans (representative_variant (P i)).2).trans him).trans
        (representative_variant (P j)).1
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => zero_le).mp h j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    unfold maximalWeights at h0
    rw [ite_eq_left hm] at h0
    exact hj h0

/-- The weights, on the flows of `u`, of the point that Theorem 4.53 names at a focus: `N(u)` in
the regimes with the monoid `[0, ∞]` (part (1)), the maximal flows of `u` with their weights in
the regime with the Booleans (part (2)), and no flow in the regimes with the trivial monoid (part
(3)). The point keeps the scalar `p` of `u`. -/
noncomputable def focusWeights (focus : ScalarFocus) (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (p : ℝ≥0∞) : I → ℝ≥0∞ :=
  match focus with
  | .finite | .goi => if p < ∞ then normalWeights P w else 0
  | .unit => if p < 1 then normalWeights P w else if p = 1 then maximalWeights P w else 0

variable [DecidableEq Symbol]

/-- **Theorem 4.53(1)–(3) (RES-041)**, the points that they name: at `F_fin`, `F_GoI` and `F_1`,
the point with the flows of `u`, the weights `focusWeights` and the scalar of `u` has the closure
of `u` at the focus. -/
theorem focusWeights_equivalent (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (focus : ScalarFocus) (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞) (p : ℝ≥0∞) :
    FocusEquivalent focus a b P P w (focusWeights focus (fun i => pack (P i)) w p) p p := by
  have hn : ∀ s, indexedNormal (fun i => pack (P i)) w s =
      indexedNormal (fun i => pack (P i)) (normalWeights (fun i => pack (P i)) w) s :=
    fun s => ((aggregate_normalWeights _ w).2 s).symm
  cases focus with
  | finite =>
    by_cases hp : p < ∞
    · rw [show focusWeights .finite (fun i => pack (P i)) w p =
        normalWeights (fun i => pack (P i)) w from ite_eq_left hp]
      exact (finite_focus_all_iff fresh hne P P w _ p p).mpr (Or.inr ⟨hp, hp, hn⟩)
    · rw [show focusWeights .finite (fun i => pack (P i)) w p = 0 from ite_eq_right hp]
      have ht : p = ∞ := top_unique (le_of_not_gt hp)
      exact (finite_focus_all_iff fresh hne P P w 0 p p).mpr (Or.inl ⟨ht, ht⟩)
  | goi =>
    by_cases hp : p < ∞
    · rw [show focusWeights .goi (fun i => pack (P i)) w p =
        normalWeights (fun i => pack (P i)) w from ite_eq_left hp]
      exact (goi_focus_iff fresh hne P P w _ p p).mpr (Or.inr ⟨hp, hp, Iff.rfl, hn⟩)
    · rw [show focusWeights .goi (fun i => pack (P i)) w p = 0 from ite_eq_right hp]
      have ht : p = ∞ := top_unique (le_of_not_gt hp)
      exact (goi_focus_iff fresh hne P P w 0 p p).mpr (Or.inl ⟨ht, ht⟩)
  | unit =>
    rcases lt_trichotomy p 1 with hp | rfl | hp
    · rw [show focusWeights .unit (fun i => pack (P i)) w p =
        normalWeights (fun i => pack (P i)) w from ite_eq_left hp]
      exact (unit_focus_below_one_iff fresh hne P P w _ p hp).mpr hn
    · rw [show focusWeights .unit (fun i => pack (P i)) w 1 =
        maximalWeights (fun i => pack (P i)) w from
        (ite_eq_right (lt_irrefl (1 : ℝ≥0∞))).trans (ite_eq_left (rfl : (1 : ℝ≥0∞) = 1))]
      exact (unit_focus_at_one_iff fresh hne P P w _).mpr
        fun s _ => maximalWeights_support (fun i => pack (P i)) w s
    · rw [show focusWeights .unit (fun i => pack (P i)) w p = 0 from
        (ite_eq_right (not_lt_of_gt hp)).trans (ite_eq_right (ne_of_gt hp))]
      exact (unit_focus_all_iff fresh hne P P w 0 p p).mpr (Or.inl ⟨hp, hp⟩)

/-- At `F_fin`, `F_GoI` and `F_1`, every finite flat point `v` with the closure of `u` has among
its flows the flows of the point that Theorem 4.53 names, as the proof of the theorem shows. -/
theorem flowSet_focusWeights_subset (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (focus : ScalarFocus) (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞) (p q : ℝ≥0∞) (h : FocusEquivalent focus a b P Q w v p q) :
    flowSet (fun i => pack (P i)) (focusWeights focus (fun i => pack (P i)) w p) ⊆
      flowSet (fun j => pack (Q j)) v := by
  classical
  have normal (hn : ∀ s, indexedNormal (fun i => pack (P i)) w s =
      indexedNormal (fun j => pack (Q j)) v s) :
      flowSet (fun i => pack (P i)) (normalWeights (fun i => pack (P i)) w) ⊆
        flowSet (fun j => pack (Q j)) v := by
    rintro s ⟨hs, hz⟩
    rw [← hs, (aggregate_normalWeights _ w).1 s] at hz
    refine ⟨hs, ?_⟩
    rw [← hs, aggregate_eq_of_indexedNormal _ _ w v hn hz]
    exact hz
  have maximal (hg : ∀ s, GroundTerm s → (indexedZeta (fun i => pack (P i)) w s = 0 ↔
      indexedZeta (fun j => pack (Q j)) v s = 0)) :
      flowSet (fun i => pack (P i)) (maximalWeights (fun i => pack (P i)) w) ⊆
        flowSet (fun j => pack (Q j)) v := by
    intro s hs
    have hm := (flowSet_maximalWeights _ w s).mp hs
    obtain ⟨hs', -⟩ := hs
    have hI := ((mem_normalSupport _ _ s).mp ((inflated_normalSupport_maximal _ w s).mpr hm)).2
    have hA := aggregate_eq_of_indexedNormal _ _ _ _
      (indexedNormal_inflate_of_support fresh _ _ w v hg) hI
    have hR : representative s ∈ positiveRepresentatives (fun j => pack (Q j)) v := by
      by_contra hR
      exact hI (hA.symm.trans (aggregate_inflate_zero _ v _ hR))
    rw [hs'] at hR
    exact (mem_positiveRepresentatives_iff_flowSet _ v s).mp hR
  have empty : flowSet (fun i => pack (P i)) (0 : I → ℝ≥0∞) ⊆
      flowSet (fun j => pack (Q j)) v := by
    rintro s ⟨-, hz⟩
    exact absurd (by unfold aggregate; exact Finset.sum_eq_zero fun _ _ => rfl) hz
  cases focus with
  | finite =>
    rcases (finite_focus_all_iff fresh hne P Q w v p q).mp h with ⟨rfl, _⟩ | ⟨hp, _, hn⟩
    · rw [show focusWeights .finite (fun i => pack (P i)) w ∞ = 0 from
        ite_eq_right (lt_irrefl ∞)]
      exact empty
    · rw [show focusWeights .finite (fun i => pack (P i)) w p =
        normalWeights (fun i => pack (P i)) w from ite_eq_left hp]
      exact normal hn
  | goi =>
    rcases (goi_focus_iff fresh hne P Q w v p q).mp h with ⟨rfl, _⟩ | ⟨hp, _, _, hn⟩
    · rw [show focusWeights .goi (fun i => pack (P i)) w ∞ = 0 from
        ite_eq_right (lt_irrefl ∞)]
      exact empty
    · rw [show focusWeights .goi (fun i => pack (P i)) w p =
        normalWeights (fun i => pack (P i)) w from ite_eq_left hp]
      exact normal hn
  | unit =>
    rcases (unit_focus_all_iff fresh hne P Q w v p q).mp h with
      ⟨hp, _⟩ | ⟨_, hp, hn⟩ | ⟨rfl, _, hg⟩
    · rw [show focusWeights .unit (fun i => pack (P i)) w p = 0 from
        (ite_eq_right (not_lt_of_gt hp)).trans (ite_eq_right (ne_of_gt hp))]
      exact empty
    · rw [show focusWeights .unit (fun i => pack (P i)) w p =
        normalWeights (fun i => pack (P i)) w from ite_eq_left hp]
      exact normal hn
    · rw [show focusWeights .unit (fun i => pack (P i)) w 1 =
        maximalWeights (fun i => pack (P i)) w from
        (ite_eq_right (lt_irrefl (1 : ℝ≥0∞))).trans (ite_eq_left (rfl : (1 : ℝ≥0∞) = 1))]
      exact maximal hg

/-- **Theorem 4.53(4) (RES-041)** at `F_fin`, `F_GoI` and `F_1`: the point that parts (1) to (3)
name has the closure of `u` at the focus, and the set of its flows takes the least value of every
measure `μ` of sets of flows that does not increase when flows are deleted, among the finite flat
points with that closure. -/
theorem focus_minimises {α : Type*} [Preorder α] (μ : Set (Term Symbol) → α) (hμ : Monotone μ)
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b) (focus : ScalarFocus)
    (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞) (p : ℝ≥0∞) :
    FocusEquivalent focus a b P P w (focusWeights focus (fun i => pack (P i)) w p) p p ∧
      ∀ (Q : J → GroundProbe.Pair Symbol) (v : J → ℝ≥0∞) (q : ℝ≥0∞),
        FocusEquivalent focus a b P Q w v p q →
        μ (flowSet (fun i => pack (P i)) (focusWeights focus (fun i => pack (P i)) w p)) ≤
          μ (flowSet (fun j => pack (Q j)) v) :=
  ⟨focusWeights_equivalent fresh hne focus P w p,
    fun Q v q h => hμ (flowSet_focusWeights_subset fresh hne focus P Q w v p q h)⟩

end QuantitativeZeta
end Contraction
