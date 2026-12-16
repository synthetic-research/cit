import TranscendentalSyntaxMathlib.Lists.Families.Interaction

/-!
# Relabelling instances

The contraction paper at a38b294d, Section 6, the remark after Definition 6.2: an isomorphism
renames the variables of the instances, `x_v ↦ x_{α v}`, and permutes the positions, carrying the
matching along, so isomorphic interactions have the same degree, weight, connectedness,
solvability, closedness and residual.

This module proves it for any map `α` of instances that keeps indices and is injective on a
finite set `V` of instances: carrying the links along `α` is a bijection from the closed
solvable matchings on `A` of the occurrences of `V` onto those of the image of `V`, which keeps
residuals and connectedness (`closedSum_image`, `connectedSum_image`), and `α` keeps the degree
and the weight of `V` (`degreeOf_image`, `weightOf_image`).
-/

namespace Contraction

open TranscendentalSyntax Configuration
open MonoidAlgebra (single)

universe u v

variable {k : Type*} {Symbol : Type u} {I : Type v} (P : Family k Symbol I) (A : Set Symbol)

namespace Family

variable [DecidableEq I]

/-- The closed solvable matchings on `A` of the occurrences of a finite set of instances. -/
noncomputable def closedMatchings (V : Finset (I × ℕ)) :
    Finset (Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ))) :=
  closedMatchingsOn A P.item (P.occurrences V)

/-- The sum of the residuals of the closed solvable matchings on `A` of the occurrences of `V`:
the expectation over `A` of the configuration of `V` (Proposition 5.2). -/
noncomputable def closedSum [Field k] (V : Finset (I × ℕ)) : ConfigurationAlgebra k Symbol :=
  ∑ M ∈ P.closedMatchings A V, single (residualOn P.item (P.occurrences V) M) 1

open Classical in
/-- The same sum over the matchings that connect `V`. -/
noncomputable def connectedSum [Field k] (V : Finset (I × ℕ)) : ConfigurationAlgebra k Symbol :=
  ∑ M ∈ P.closedMatchings A V with IsConnected V M, single (residualOn P.item (P.occurrences V) M) 1

end Family

/-- An instance map acting on occurrences. -/
def liftOcc (α : I × ℕ → I × ℕ) (o : (I × ℕ) × ℕ) : (I × ℕ) × ℕ := (α o.1, o.2)

section Transport

variable {P} {V : Finset (I × ℕ)} {α : I × ℕ → I × ℕ}

theorem degreeOf_image [DecidableEq I] (hα : Set.InjOn α V) (hidx : ∀ v ∈ V, (α v).1 = v.1) :
    P.degreeOf (V.image α) = P.degreeOf V := by
  rw [Family.degreeOf, Finset.sum_image hα]
  exact Finset.sum_congr rfl fun v hv => by rw [hidx v hv]

theorem weightOf_image [DecidableEq I] [CommMonoid k] (hα : Set.InjOn α V) (hidx : ∀ v ∈ V, (α v).1 = v.1) :
    P.weightOf (V.image α) = P.weightOf V := by
  rw [Family.weightOf, Finset.prod_image hα]
  exact Finset.prod_congr rfl fun v hv => by rw [hidx v hv]

theorem occurrences_image [DecidableEq I] (hidx : ∀ v ∈ V, (α v).1 = v.1) :
    (P.occurrences V).image (liftOcc α) = P.occurrences (V.image α) := by
  ext o'
  rw [Finset.mem_image, P.mem_occurrences, Finset.mem_image]
  constructor
  · rintro ⟨o, ho, rfl⟩
    rw [P.mem_occurrences] at ho
    exact ⟨⟨o.1, ho.1, rfl⟩, by simpa [liftOcc, hidx o.1 ho.1] using ho.2⟩
  · rintro ⟨⟨v, hv, h⟩, hp⟩
    refine ⟨(v, o'.2), P.mem_occurrences.2 ⟨hv, ?_⟩, by rw [liftOcc, h]⟩
    rw [← h, hidx v hv] at hp
    exact hp

theorem injOn_liftOcc [DecidableEq I] (hα : Set.InjOn α V) : Set.InjOn (liftOcc α) (P.occurrences V) := by
  intro o ho o' ho' h
  simp only [liftOcc, Prod.mk.injEq] at h
  exact Prod.ext (hα (P.mem_occurrences.1 ho).1 (P.mem_occurrences.1 ho').1 h.1) h.2

theorem exists_perm_item (hα : Set.InjOn α V) (hidx : ∀ v ∈ V, (α v).1 = v.1) :
    ∃ σ : Equiv.Perm ℕ, ∀ o, o.1 ∈ V → P.item (liftOcc α o) = (P.item o).rename σ := by
  classical
  let cα : ℕ → ℕ := fun c => if h : ∃ v ∈ V, P.code v = c then P.code (α h.choose) else c
  have hcα : ∀ v ∈ V, cα (P.code v) = P.code (α v) := by
    intro v hv
    simp only [cα]
    split_ifs with h
    · rw [P.code_injective h.choose_spec.2]
    · exact absurd ⟨v, hv, rfl⟩ h
  let g : ℕ → ℕ := fun y => Nat.pair (cα (Nat.unpair y).1) (Nat.unpair y).2
  have hg : ∀ v ∈ V, ∀ x, g (Nat.pair (P.code v) x) = Nat.pair (P.code (α v)) x := by
    intro v hv x
    simp only [g, Nat.unpair_pair, hcα v hv]
  let S : Finset ℕ := V.biUnion fun v =>
    (insert 0 ((P.clause v.1).flatMap Item.vars).toFinset).image (Nat.pair (P.code v))
  have hS : ∀ y ∈ S, ∃ v ∈ V, ∃ x, y = Nat.pair (P.code v) x := by
    intro y hy
    obtain ⟨v, hv, hy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨v, hv, x, rfl⟩
  obtain ⟨σ, hσ, -⟩ := exists_perm_extend (S := S) (V := S ∪ S.image g) (f := g)
    Finset.subset_union_left
    (fun y hy => Finset.mem_union_right _ (Finset.mem_image_of_mem g hy)) (by
      intro y hy y' hy' h
      obtain ⟨v, hv, x, rfl⟩ := hS y hy
      obtain ⟨v', hv', x', rfl⟩ := hS y' hy'
      rw [hg v hv, hg v' hv', Nat.pair_eq_pair] at h
      rw [hα hv hv' (P.code_injective h.1), h.2])
  refine ⟨σ, fun o ho => ?_⟩
  rw [Family.item, Family.item, liftOcc, Item.rename_rename, hidx o.1 ho]
  refine Item.rename_congr fun x hx => ?_
  rw [Function.comp_apply, hσ, hg o.1 ho]
  refine Finset.mem_biUnion.2 ⟨o.1, ho, Finset.mem_image_of_mem _ ?_⟩
  by_cases hp : o.2 < (P.clause o.1.1).length
  · refine Finset.mem_insert_of_mem ?_
    rw [List.mem_toFinset, List.mem_flatMap]
    refine ⟨_, List.getElem_mem hp, ?_⟩
    rwa [List.getD_eq_getElem _ _ hp] at hx
  · rw [List.getD_eq_default _ _ (not_lt.1 hp)] at hx
    have hx0 : x = 0 := by simpa [TranscendentalSyntax.Item.vars, Term.vars] using hx
    rw [hx0]
    exact Finset.mem_insert_self _ _

variable [DecidableEq I] {M : Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ))}

theorem imagePairs_imagePairs {F G : (I × ℕ) × ℕ → (I × ℕ) × ℕ}
    (h : ∀ Q ∈ M, G (F Q.1) = Q.1 ∧ G (F Q.2) = Q.2) : imagePairs G (imagePairs F M) = M := by
  rw [imagePairs, imagePairs, Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := M)]
  exact Finset.image_congr fun Q hQ => Prod.ext (h Q hQ).1 (h Q hQ).2

theorem linked_imagePairs {a b : I × ℕ} (h : Linked M a b) :
    Linked (imagePairs (liftOcc α) M) (α a) (α b) := by
  obtain ⟨Q, hQ, h⟩ := h
  refine ⟨(liftOcc α Q.1, liftOcc α Q.2), mem_imagePairs.2 ⟨Q, hQ, rfl⟩, ?_⟩
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact .inl ⟨by simp [liftOcc, h₁], by simp [liftOcc, h₂]⟩
  · exact .inr ⟨by simp [liftOcc, h₁], by simp [liftOcc, h₂]⟩

theorem reflTransGen_imagePairs (hα : Set.InjOn α V) (hM : ∀ Q ∈ M, Q.1.1 ∈ V ∧ Q.2.1 ∈ V)
    {a b : I × ℕ} (ha : a ∈ V) (hb : b ∈ V) :
    Relation.ReflTransGen (Linked (imagePairs (liftOcc α) M)) (α a) (α b) ↔
      Relation.ReflTransGen (Linked M) a b := by
  constructor
  · intro h
    suffices ∀ w', Relation.ReflTransGen (Linked (imagePairs (liftOcc α) M)) (α a) w' →
        ∃ w ∈ V, α w = w' ∧ Relation.ReflTransGen (Linked M) a w by
      obtain ⟨w, hw, hw', hr⟩ := this _ h
      rwa [← hα hw hb hw']
    intro w' hw'
    induction hw' with
    | refl => exact ⟨a, ha, rfl, .refl⟩
    | tail _ hl ih =>
      obtain ⟨w, hw, rfl, hr⟩ := ih
      obtain ⟨Q', hQ', hl⟩ := hl
      obtain ⟨Q, hQ, rfl⟩ := mem_imagePairs.1 hQ'
      simp only [liftOcc] at hl
      rcases hl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have := hα (hM Q hQ).1 hw h₁
        exact ⟨Q.2.1, (hM Q hQ).2, h₂, hr.tail ⟨Q, hQ, .inl ⟨this, rfl⟩⟩⟩
      · have := hα (hM Q hQ).2 hw h₂
        exact ⟨Q.1.1, (hM Q hQ).1, h₁, hr.tail ⟨Q, hQ, .inr ⟨rfl, this⟩⟩⟩
  · intro h
    clear hb
    induction h with
    | refl => exact .refl
    | tail _ hl ih => exact ih.tail (linked_imagePairs hl)

theorem isConnected_imagePairs (hα : Set.InjOn α V) (hM : ∀ Q ∈ M, Q.1.1 ∈ V ∧ Q.2.1 ∈ V) :
    IsConnected (V.image α) (imagePairs (liftOcc α) M) ↔ IsConnected V M := by
  simp only [IsConnected, Finset.image_nonempty]
  refine and_congr_right fun _ => ⟨fun h a ha b hb => ?_, fun h a' ha' b' hb' => ?_⟩
  · exact (reflTransGen_imagePairs hα hM ha hb).1
      (h _ (Finset.mem_image_of_mem α ha) _ (Finset.mem_image_of_mem α hb))
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    exact (reflTransGen_imagePairs hα hM ha hb).2 (h a ha b hb)

/-- The pairs of a matching of the occurrences of `V` join instances of `V`. -/
theorem instances_mem_of_mem_closedMatchings (hM : M ∈ P.closedMatchings A V) :
    ∀ Q ∈ M, Q.1.1 ∈ V ∧ Q.2.1 ∈ V := fun Q hQ =>
  ⟨(P.mem_occurrences.1 ((mem_closedMatchingsOn.1 hM).1 Q hQ).1).1,
    (P.mem_occurrences.1 ((mem_closedMatchingsOn.1 hM).1 Q hQ).2).1⟩

variable (hα : Set.InjOn α V) (hidx : ∀ v ∈ V, (α v).1 = v.1)
include hα hidx

theorem mem_closedMatchings_image (hM : M ∈ P.closedMatchings A V) :
    imagePairs (liftOcc α) M ∈ P.closedMatchings A (V.image α) := by
  obtain ⟨σ, hσ⟩ := exists_perm_item (P := P) hα hidx
  have he : ∀ o ∈ P.occurrences V, P.item (liftOcc α o) = (P.item o).rename σ :=
    fun o ho => hσ o (P.mem_occurrences.1 ho).1
  obtain ⟨hp, hm, hs, hc⟩ := mem_closedMatchingsOn.1 hM
  have hF := injOn_liftOcc (P := P) hα
  rw [Family.closedMatchings, ← occurrences_image hidx]
  exact mem_closedMatchingsOn.2 ⟨pairsIn_imagePairs hp, (isMatching_imagePairs hF he hp).2 hm,
    (solvable_imagePairs hF he hp).2 hs, (isClosedOn_imagePairs hF he hp).2 hc⟩

theorem residualOn_image (hM : M ∈ P.closedMatchings A V) :
    residualOn P.item (P.occurrences (V.image α)) (imagePairs (liftOcc α) M) =
      residualOn P.item (P.occurrences V) M := by
  obtain ⟨σ, hσ⟩ := exists_perm_item (P := P) hα hidx
  have he : ∀ o ∈ P.occurrences V, P.item (liftOcc α o) = (P.item o).rename σ :=
    fun o ho => hσ o (P.mem_occurrences.1 ho).1
  obtain ⟨hp, -, hs, -⟩ := mem_closedMatchingsOn.1 hM
  rw [← occurrences_image hidx]
  exact residualOn_imagePairs (injOn_liftOcc hα) he hp hs

/-- Carrying the links along `α` is a bijection of the closed solvable matchings. -/
theorem sum_closedMatchings_image {β : Type*} [AddCommMonoid β]
    (g : Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ)) → β)
    (g' : Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ)) → β)
    (hg : ∀ M ∈ P.closedMatchings A V, g' (imagePairs (liftOcc α) M) = g M) :
    ∑ M ∈ P.closedMatchings A (V.image α), g' M = ∑ M ∈ P.closedMatchings A V, g M := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨v₀, -⟩
  · rw [Finset.image_empty]
    refine Finset.sum_congr rfl fun M hM => ?_
    have h₀ : M = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun Q hQ => ?_
      exact Finset.notMem_empty _ (instances_mem_of_mem_closedMatchings A hM Q hQ).1
    have := hg M hM
    rw [h₀] at this ⊢
    rwa [show imagePairs (liftOcc α) (∅ : Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ))) = ∅ from
      Finset.image_empty _] at this
  have : Nonempty (I × ℕ) := ⟨v₀⟩
  set β' := Function.invFunOn α (V : Set (I × ℕ))
  have hβα : ∀ v ∈ V, β' (α v) = v := fun v hv => hα.leftInvOn_invFunOn hv
  have hβ : Set.InjOn β' (V.image α) := by
    intro a' ha' b' hb' h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    rw [hβα a ha, hβα b hb] at h
    rw [h]
  have hβidx : ∀ v' ∈ V.image α, (β' v').1 = v'.1 := by
    intro v' hv'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
    rw [hβα v hv, hidx v hv]
  have himage : (V.image α).image β' = V := by
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := V)]
    exact Finset.image_congr fun v hv => hβα v hv
  symm
  refine Finset.sum_nbij' (imagePairs (liftOcc α)) (imagePairs (liftOcc β'))
    (fun M hM => mem_closedMatchings_image A hα hidx hM) (fun M hM => ?_) (fun M hM => ?_)
    (fun M hM => ?_) (fun M hM => (hg M hM).symm)
  · have := mem_closedMatchings_image A hβ hβidx hM
    rwa [himage] at this
  · refine imagePairs_imagePairs fun Q hQ => ?_
    have h := instances_mem_of_mem_closedMatchings A hM Q hQ
    exact ⟨by rw [liftOcc, liftOcc, hβα _ h.1], by rw [liftOcc, liftOcc, hβα _ h.2]⟩
  · refine imagePairs_imagePairs fun Q hQ => ?_
    have h := instances_mem_of_mem_closedMatchings A hM Q hQ
    obtain ⟨a, ha, ha'⟩ := Finset.mem_image.1 h.1
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.1 h.2
    refine ⟨?_, ?_⟩
    · show (α (β' Q.1.1), Q.1.2) = Q.1
      rw [← ha', hβα a ha, ha']
    · show (α (β' Q.2.1), Q.2.2) = Q.2
      rw [← hb', hβα b hb, hb']

/-- Relabelling the instances keeps the sum of the residuals of the closed solvable matchings. -/
theorem closedSum_image [Field k] : P.closedSum A (V.image α) = P.closedSum A V :=
  sum_closedMatchings_image A hα hidx _ _ fun M hM => by
    rw [residualOn_image A hα hidx hM]

/-- Relabelling the instances keeps the sum over the connected closed solvable matchings. -/
theorem connectedSum_image [Field k] : P.connectedSum A (V.image α) = P.connectedSum A V := by
  classical
  rw [Family.connectedSum, Family.connectedSum, Finset.sum_filter, Finset.sum_filter]
  refine sum_closedMatchings_image A hα hidx _ _ fun M hM => ?_
  rw [isConnected_imagePairs hα (instances_mem_of_mem_closedMatchings A hM),
    residualOn_image A hα hidx hM]

end Transport

end Contraction
