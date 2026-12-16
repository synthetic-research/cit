import TranscendentalSyntaxMathlib.Lists.Families.Relabelling

/-!
# Components of interactions

The contraction paper at a38b294d, Section 6, Lemma 6.8(1) (components): the components of an
interaction are the interactions on the classes of its instances under the links. An interaction
is solvable, or closed, exactly when each of its components is, and its residual is the product
of theirs, since different components share no variable (Lemma 2.9).

This module proves the form of Lemma 6.8(1) that the proof of Theorem 6.4 uses, for finite sets
of instances `V`: the closed solvable matchings of the occurrences of `V` correspond, for an
instance `v` of `V`, to a set `B` of instances containing `v`, a connected closed solvable
matching of `B` (the component of `v`), and a closed solvable matching of the rest
(`closedSum_eq_sum_component`). Weighting each instance by its degree gives
`deg(V) f(V) = ∑_{B ⊆ V} deg(B) c(B) f(V \ B)` (`degreeOf_smul_closedSum`), where `f` sums over
all closed solvable matchings and `c` over the connected ones. Lemma 6.8(2) and (3), on
automorphism groups and isomorphism classes of disconnected interactions, are not formalised:
the proof of Theorem 6.4 here counts labelled interactions instead (`TranscendentalSyntaxMathlib.Lists.Families.Correspondence`).
-/

namespace Contraction

open TranscendentalSyntax Configuration
open MonoidAlgebra (single)

universe u v

variable {k : Type*} {Symbol : Type u} {I : Type v} [DecidableEq I] (P : Family k Symbol I)
  (A : Set Symbol)

namespace Family

theorem occurrences_union (B C : Finset (I × ℕ)) :
    P.occurrences (B ∪ C) = P.occurrences B ∪ P.occurrences C := by
  ext o
  simp only [Finset.mem_union, P.mem_occurrences]
  tauto

theorem occurrences_mono {B C : Finset (I × ℕ)} (h : B ⊆ C) :
    P.occurrences B ⊆ P.occurrences C := fun _ ho =>
  P.mem_occurrences.2 ⟨h (P.mem_occurrences.1 ho).1, (P.mem_occurrences.1 ho).2⟩

theorem disjoint_occurrences {B C : Finset (I × ℕ)} (h : Disjoint B C) :
    Disjoint (P.occurrences B) (P.occurrences C) :=
  Finset.disjoint_left.2 fun _ ho ho' =>
    Finset.disjoint_left.1 h (P.mem_occurrences.1 ho).1 (P.mem_occurrences.1 ho').1

omit [DecidableEq I] in
theorem mem_vars_item {o : (I × ℕ) × ℕ} {x : ℕ} (h : x ∈ (P.item o).vars) :
    ∃ y, x = Nat.pair (P.code o.1) y := by
  rw [item, Item.mem_vars_rename] at h
  obtain ⟨y, -, rfl⟩ := h
  exact ⟨y, rfl⟩

/-- Items of different instances share no variable. -/
theorem apart_of_disjoint {B C : Finset (I × ℕ)} (h : Disjoint B C) :
    ∀ x, (∃ o ∈ P.occurrences B, x ∈ (P.item o).vars) →
      ¬ ∃ o ∈ P.occurrences C, x ∈ (P.item o).vars := by
  rintro x ⟨o, ho, hx⟩ ⟨o', ho', hx'⟩
  obtain ⟨y, rfl⟩ := P.mem_vars_item hx
  obtain ⟨y', hy'⟩ := P.mem_vars_item hx'
  rw [Nat.pair_eq_pair] at hy'
  have := P.code_injective hy'.1
  exact Finset.disjoint_left.1 h (P.mem_occurrences.1 ho).1
    (this ▸ (P.mem_occurrences.1 ho').1)

variable {B C : Finset (I × ℕ)} {M₁ M₂ : Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ))}

/-- **Lemma 6.8(1), side by side.** Closed solvable matchings of two disjoint sets of instances
make one of their union. -/
theorem union_mem_closedMatchings (h : Disjoint B C) (h₁ : M₁ ∈ P.closedMatchings A B)
    (h₂ : M₂ ∈ P.closedMatchings A C) : M₁ ∪ M₂ ∈ P.closedMatchings A (B ∪ C) := by
  obtain ⟨hp₁, hm₁, hs₁, hc₁⟩ := mem_closedMatchingsOn.1 h₁
  obtain ⟨hp₂, hm₂, hs₂, hc₂⟩ := mem_closedMatchingsOn.1 h₂
  have hd := P.disjoint_occurrences h
  rw [closedMatchings, occurrences_union]
  exact mem_closedMatchingsOn.2 ⟨hp₁.union hp₂, (isMatching_union hd hp₁ hp₂).2 ⟨hm₁, hm₂⟩,
    (solvable_union hd hp₁ hp₂ (P.apart_of_disjoint h)).2 ⟨hs₁, hs₂⟩,
    (isClosedOn_union hd hp₁ hp₂).2 ⟨hc₁, hc₂⟩⟩

/-- **Lemma 6.8(1), residuals.** The residual of two disjoint parts is the product of theirs. -/
theorem residualOn_union_instances (h : Disjoint B C) (h₁ : M₁ ∈ P.closedMatchings A B)
    (h₂ : M₂ ∈ P.closedMatchings A C) :
    residualOn P.item (P.occurrences (B ∪ C)) (M₁ ∪ M₂) =
      residualOn P.item (P.occurrences B) M₁ * residualOn P.item (P.occurrences C) M₂ := by
  obtain ⟨hp₁, -, hs₁, -⟩ := mem_closedMatchingsOn.1 h₁
  obtain ⟨hp₂, -, hs₂, -⟩ := mem_closedMatchingsOn.1 h₂
  rw [occurrences_union]
  exact residualOn_union (P.disjoint_occurrences h) hp₁ hp₂ (P.apart_of_disjoint h) hs₁ hs₂

/-! ## The component of an instance -/

variable {V : Finset (I × ℕ)} {M : Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ))} {v : I × ℕ}

open Classical in
/-- The instances of `V` joined to `v` by a chain of links of `M`. -/
noncomputable def componentOf (V : Finset (I × ℕ)) (M : Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ)))
    (v : I × ℕ) : Finset (I × ℕ) :=
  V.filter fun u => Relation.ReflTransGen (Linked M) v u

omit [DecidableEq I] in
theorem mem_componentOf {u : I × ℕ} :
    u ∈ componentOf V M v ↔ u ∈ V ∧ Relation.ReflTransGen (Linked M) v u := by
  classical
  simp only [componentOf, Finset.mem_filter]

omit [DecidableEq I] in
theorem componentOf_subset : componentOf V M v ⊆ V := by
  classical
  exact Finset.filter_subset _ _

omit [DecidableEq I] in
theorem linked_of_mem {Q : ((I × ℕ) × ℕ) × ((I × ℕ) × ℕ)} (hQ : Q ∈ M) :
    Linked M Q.1.1 Q.2.1 :=
  ⟨Q, hQ, .inl ⟨rfl, rfl⟩⟩

omit [DecidableEq I] in
theorem fst_mem_componentOf_iff (hM : ∀ Q ∈ M, Q.1.1 ∈ V ∧ Q.2.1 ∈ V)
    {Q : ((I × ℕ) × ℕ) × ((I × ℕ) × ℕ)} (hQ : Q ∈ M) :
    Q.1.1 ∈ componentOf V M v ↔ Q.2.1 ∈ componentOf V M v := by
  rw [mem_componentOf, mem_componentOf]
  exact ⟨fun h => ⟨(hM Q hQ).2, h.2.tail (linked_of_mem hQ)⟩,
    fun h => ⟨(hM Q hQ).1, h.2.tail (linked_of_mem hQ).symm⟩⟩

omit [DecidableEq I] in
theorem reflTransGen_linked_symm {a b : I × ℕ} (h : Relation.ReflTransGen (Linked M) a b) :
    Relation.ReflTransGen (Linked M) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hl ih => exact .head hl.symm ih

theorem reflTransGen_filter_componentOf (hM : ∀ Q ∈ M, Q.1.1 ∈ V ∧ Q.2.1 ∈ V) {u : I × ℕ}
    (h : Relation.ReflTransGen (Linked M) v u) :
    Relation.ReflTransGen (Linked (M.filter fun Q => Q.1.1 ∈ componentOf V M v)) v u := by
  induction h with
  | refl => exact .refl
  | @tail w u' hvw hl ih =>
    obtain ⟨Q, hQ, hl'⟩ := hl
    have hQ₁ : Q.1.1 ∈ componentOf V M v := by
      rw [mem_componentOf]
      refine ⟨(hM Q hQ).1, ?_⟩
      rcases hl' with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
      · rw [h₁]
        exact hvw
      · rw [h₁]
        exact hvw.tail ⟨Q, hQ, .inr ⟨h₁, h₂⟩⟩
    exact ih.tail ⟨Q, Finset.mem_filter.2 ⟨hQ, hQ₁⟩, hl'⟩

variable {P A}

theorem filter_componentOf_mem (hM : M ∈ P.closedMatchings A V) :
    M.filter (fun Q => Q.1.1 ∈ componentOf V M v) ∈ P.closedMatchings A (componentOf V M v) := by
  have hV := instances_mem_of_mem_closedMatchings A hM
  obtain ⟨hp, hm, hs, hc⟩ := mem_closedMatchingsOn.1 hM
  have hsub : M.filter (fun Q => Q.1.1 ∈ componentOf V M v) ⊆ M := Finset.filter_subset _ _
  refine mem_closedMatchingsOn.2 ⟨fun Q hQ => ?_, hm.subset hsub, hs.mono hsub, ?_⟩
  · obtain ⟨hQ, h₁⟩ := Finset.mem_filter.1 hQ
    exact ⟨P.mem_occurrences.2 ⟨h₁, (P.mem_occurrences.1 (hp Q hQ).1).2⟩,
      P.mem_occurrences.2 ⟨(fst_mem_componentOf_iff hV hQ).1 h₁,
        (P.mem_occurrences.1 (hp Q hQ).2).2⟩⟩
  · intro o ho hA
    have ho' := P.mem_occurrences.1 ho
    obtain ⟨Q, hQ, hQo⟩ := mem_support.1
      (hc o (P.mem_occurrences.2 ⟨(mem_componentOf.1 ho'.1).1, ho'.2⟩) hA)
    refine mem_support.2 ⟨Q, Finset.mem_filter.2 ⟨hQ, ?_⟩, hQo⟩
    rcases hQo with h | h
    · rw [h]
      exact ho'.1
    · rw [fst_mem_componentOf_iff hV hQ, h]
      exact ho'.1

theorem isConnected_filter_componentOf (hM : M ∈ P.closedMatchings A V) (hv : v ∈ V) :
    IsConnected (componentOf V M v) (M.filter fun Q => Q.1.1 ∈ componentOf V M v) := by
  have hV := instances_mem_of_mem_closedMatchings A hM
  refine ⟨⟨v, mem_componentOf.2 ⟨hv, .refl⟩⟩, fun u hu u' hu' => ?_⟩
  exact (reflTransGen_linked_symm
      (reflTransGen_filter_componentOf hV (mem_componentOf.1 hu).2)).trans
    (reflTransGen_filter_componentOf hV (mem_componentOf.1 hu').2)

theorem filter_not_componentOf_mem (hM : M ∈ P.closedMatchings A V) :
    M.filter (fun Q => Q.1.1 ∉ componentOf V M v) ∈
      P.closedMatchings A (V \ componentOf V M v) := by
  have hV := instances_mem_of_mem_closedMatchings A hM
  obtain ⟨hp, hm, hs, hc⟩ := mem_closedMatchingsOn.1 hM
  have hsub : M.filter (fun Q => Q.1.1 ∉ componentOf V M v) ⊆ M := Finset.filter_subset _ _
  refine mem_closedMatchingsOn.2 ⟨fun Q hQ => ?_, hm.subset hsub, hs.mono hsub, ?_⟩
  · obtain ⟨hQ, h₁⟩ := Finset.mem_filter.1 hQ
    exact ⟨P.mem_occurrences.2 ⟨Finset.mem_sdiff.2 ⟨(hV Q hQ).1, h₁⟩,
        (P.mem_occurrences.1 (hp Q hQ).1).2⟩,
      P.mem_occurrences.2 ⟨Finset.mem_sdiff.2 ⟨(hV Q hQ).2,
        fun h => h₁ ((fst_mem_componentOf_iff hV hQ).2 h)⟩, (P.mem_occurrences.1 (hp Q hQ).2).2⟩⟩
  · intro o ho hA
    have ho' := P.mem_occurrences.1 ho
    obtain ⟨Q, hQ, hQo⟩ := mem_support.1
      (hc o (P.mem_occurrences.2 ⟨(Finset.mem_sdiff.1 ho'.1).1, ho'.2⟩) hA)
    refine mem_support.2 ⟨Q, Finset.mem_filter.2 ⟨hQ, ?_⟩, hQo⟩
    rcases hQo with h | h
    · rw [h]
      exact (Finset.mem_sdiff.1 ho'.1).2
    · rw [fst_mem_componentOf_iff hV hQ, h]
      exact (Finset.mem_sdiff.1 ho'.1).2

variable {B : Finset (I × ℕ)} {M₁ M₂ : Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ))}

theorem componentOf_union (hB : B ⊆ V) (hv : v ∈ B) (h₁ : M₁ ∈ P.closedMatchings A B)
    (hc : IsConnected B M₁) (h₂ : M₂ ∈ P.closedMatchings A (V \ B)) :
    componentOf V (M₁ ∪ M₂) v = B := by
  have hV₁ := instances_mem_of_mem_closedMatchings A h₁
  have hV₂ := instances_mem_of_mem_closedMatchings A h₂
  ext u
  rw [mem_componentOf]
  constructor
  · rintro ⟨-, h⟩
    induction h with
    | refl => exact hv
    | tail _ hl ih =>
      obtain ⟨Q, hQ, hl⟩ := hl
      rcases Finset.mem_union.1 hQ with hQ | hQ
      · rcases hl with ⟨-, h⟩ | ⟨h, -⟩
        · exact h ▸ (hV₁ Q hQ).2
        · exact h ▸ (hV₁ Q hQ).1
      · exfalso
        rcases hl with ⟨h, -⟩ | ⟨-, h⟩
        · exact (Finset.mem_sdiff.1 (hV₂ Q hQ).1).2 (h ▸ ih)
        · exact (Finset.mem_sdiff.1 (hV₂ Q hQ).2).2 (h ▸ ih)
  · intro hu
    exact ⟨hB hu, Relation.ReflTransGen.mono (fun _ _ ⟨Q, hQ, h⟩ =>
      ⟨Q, Finset.mem_union_left _ hQ, h⟩) _ _ (hc.2 v hv u hu)⟩

theorem filter_union_componentOf (h₁ : M₁ ∈ P.closedMatchings A B)
    (h₂ : M₂ ∈ P.closedMatchings A (V \ B)) :
    (M₁ ∪ M₂).filter (fun Q => Q.1.1 ∈ B) = M₁ ∧ (M₁ ∪ M₂).filter (fun Q => Q.1.1 ∉ B) = M₂ := by
  have hV₁ := instances_mem_of_mem_closedMatchings A h₁
  have hV₂ := instances_mem_of_mem_closedMatchings A h₂
  have hn : ∀ Q ∈ M₂, Q.1.1 ∉ B := fun Q hQ => (Finset.mem_sdiff.1 (hV₂ Q hQ).1).2
  constructor
  · ext Q
    simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨h, h'⟩ => h.resolve_right fun h₂ => hn Q h₂ h', fun h => ⟨.inl h, (hV₁ Q h).1⟩⟩
  · ext Q
    simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨h, h'⟩ => h.resolve_left fun h₁ => h' (hV₁ Q h₁).1, fun h => ⟨.inr h, hn Q h⟩⟩

variable (P A)

/-- **Lemma 6.8(1), labelled.** The closed solvable matchings of the occurrences of `V`
correspond to the component `B` of an instance `v`, a connected closed solvable matching of
`B` and a closed solvable matching of the rest: `f(V) = ∑_{v ∈ B ⊆ V} c(B) f(V \ B)`. -/
theorem closedSum_eq_sum_component [Field k] (hv : v ∈ V) :
    P.closedSum A V = ∑ B ∈ V.powerset with v ∈ B, P.connectedSum A B * P.closedSum A (V \ B) := by
  classical
  let T := (V.powerset.filter (v ∈ ·)).sigma fun B =>
    ((P.closedMatchings A B).filter (IsConnected B)) ×ˢ P.closedMatchings A (V \ B)
  let F : (Σ _ : Finset (I × ℕ), Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ)) ×
      Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ))) → ConfigurationAlgebra k Symbol := fun x =>
    single (residualOn P.item (P.occurrences x.1) x.2.1) 1 *
      single (residualOn P.item (P.occurrences (V \ x.1)) x.2.2) 1
  have hT : ∑ B ∈ V.powerset with v ∈ B, P.connectedSum A B * P.closedSum A (V \ B) =
      ∑ x ∈ T, F x := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_product, Family.connectedSum, Family.closedSum, Finset.sum_mul_sum]
  rw [hT, Family.closedSum]
  refine Finset.sum_nbij' (fun M => ⟨componentOf V M v,
      (M.filter fun Q => Q.1.1 ∈ componentOf V M v, M.filter fun Q => Q.1.1 ∉ componentOf V M v)⟩)
    (fun x => x.2.1 ∪ x.2.2) (fun M hM => ?_) (fun x hx => ?_) (fun M _ => ?_) (fun x hx => ?_)
    (fun M hM => ?_)
  · refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2 componentOf_subset,
      mem_componentOf.2 ⟨hv, .refl⟩⟩, Finset.mem_product.2 ⟨Finset.mem_filter.2
        ⟨filter_componentOf_mem hM, isConnected_filter_componentOf hM hv⟩,
      filter_not_componentOf_mem hM⟩⟩
  · obtain ⟨hB, hx⟩ := Finset.mem_sigma.1 hx
    obtain ⟨hB, -⟩ := Finset.mem_filter.1 hB
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hx
    have := P.union_mem_closedMatchings A Finset.disjoint_sdiff (Finset.mem_filter.1 h₁).1 h₂
    rwa [Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hB)] at this
  · exact Finset.filter_union_filter_not_eq _ _
  · obtain ⟨hB, hx⟩ := Finset.mem_sigma.1 hx
    obtain ⟨hB, hvB⟩ := Finset.mem_filter.1 hB
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hx
    obtain ⟨h₁, hc⟩ := Finset.mem_filter.1 h₁
    have hcomp := componentOf_union (Finset.mem_powerset.1 hB) hvB h₁ hc h₂
    obtain ⟨hf₁, hf₂⟩ := filter_union_componentOf h₁ h₂
    rcases x with ⟨B, M₁, M₂⟩
    simp only at hcomp hf₁ hf₂ ⊢
    rw [hcomp, hf₁, hf₂]
  · simp only [F]
    rw [MonoidAlgebra.single_mul_single, mul_one, ← P.residualOn_union_instances A Finset.disjoint_sdiff
      (filter_componentOf_mem hM) (filter_not_componentOf_mem hM),
      Finset.union_sdiff_of_subset componentOf_subset, Finset.filter_union_filter_not_eq]

/-- **Lemma 6.8(1), weighted by degrees.** `deg(V) f(V) = ∑_{B ⊆ V} deg(B) c(B) f(V \ B)`. -/
theorem degreeOf_smul_closedSum [Field k] (V : Finset (I × ℕ)) :
    P.degreeOf V • P.closedSum A V =
      ∑ B ∈ V.powerset, P.degreeOf B • (P.connectedSum A B * P.closedSum A (V \ B)) := by
  classical
  calc P.degreeOf V • P.closedSum A V
      = ∑ u ∈ V, ∑ B ∈ V.powerset with u ∈ B,
          P.degree u.1 • (P.connectedSum A B * P.closedSum A (V \ B)) := by
        rw [Family.degreeOf, Finset.sum_smul]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [P.closedSum_eq_sum_component A hu, Finset.smul_sum]
    _ = ∑ B ∈ V.powerset, ∑ u ∈ B,
          P.degree u.1 • (P.connectedSum A B * P.closedSum A (V \ B)) := by
        refine Finset.sum_comm' fun u B => ?_
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun ⟨hu, hB, huB⟩ => ⟨huB, hB⟩, fun ⟨huB, hB⟩ => ⟨hB huB, hB, huB⟩⟩
    _ = _ := by
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [Family.degreeOf, Finset.sum_smul]

end Family

end Contraction
