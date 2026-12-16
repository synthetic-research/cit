import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Expectation

/-!
# Matchings on a finite set of positions

The interactions of Section 6 of the contraction paper at a38b294d are matchings between the
occurrences of finitely many instances, inside the occurrences of all instances, which form an
infinite type. This module restates Definition 2.6, Lemma 2.9 and Proposition 5.2 for the
positions of a finite set `S` inside a family indexed by any type:

* pairs between positions of `S` (`PairsIn`), closed on `S` (`IsClosedOn`), and the contraction
  of the configuration of the positions of `S` along them (`residualOn`);
* invariance under a map of positions, injective on `S`, that renames the items
  (`isMatching_imagePairs`, `solvable_imagePairs`, `isClosedOn_imagePairs`,
  `residualOn_imagePairs`);
* Lemma 2.9 for two disjoint sets of positions with no variable in common
  (`isMatching_union`, `solvable_union`, `isClosedOn_union`, `residualOn_union`);
* Proposition 5.2 for the configuration of the positions of `S`
  (`expectationMap_ofFamily_on`).
-/

namespace Contraction

open TranscendentalSyntax FiniteUnification Configuration
open MonoidAlgebra (single)

universe u

variable {Symbol : Type u}

section Restrict

variable {ι : Type*}

/-- The pairs of `M` join positions of `S`. -/
def PairsIn (S : Finset ι) (M : Finset (ι × ι)) : Prop := ∀ Q ∈ M, Q.1 ∈ S ∧ Q.2 ∈ S

theorem PairsIn.mono {S : Finset ι} {M M' : Finset (ι × ι)} (h : PairsIn S M) (h' : M' ⊆ M) :
    PairsIn S M' := fun Q hQ => h Q (h' hQ)

/-- Pairs of positions of `S`, as pairs of positions. -/
def extendPairs (S : Finset ι) (M : Finset (S × S)) : Finset (ι × ι) :=
  M.map ⟨fun Q => (Q.1.1, Q.2.1), fun Q Q' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)⟩

theorem mem_extendPairs {S : Finset ι} {M : Finset (S × S)} {Q : ι × ι} :
    Q ∈ extendPairs S M ↔ ∃ h : Q.1 ∈ S ∧ Q.2 ∈ S, (⟨Q.1, h.1⟩, ⟨Q.2, h.2⟩) ∈ M := by
  rw [extendPairs, Finset.mem_map]
  constructor
  · rintro ⟨Q', hQ', rfl⟩
    exact ⟨⟨Q'.1.2, Q'.2.2⟩, hQ'⟩
  · rintro ⟨h, hQ⟩
    exact ⟨_, hQ, rfl⟩

theorem pairsIn_extendPairs (S : Finset ι) (M : Finset (S × S)) : PairsIn S (extendPairs S M) :=
  fun _ hQ => (mem_extendPairs.1 hQ).1

variable [DecidableEq ι]

/-- The pairs of `M` between positions of `S`, as pairs of `S`. -/
def restrictPairs (S : Finset ι) (M : Finset (ι × ι)) : Finset (S × S) :=
  Finset.univ.filter fun Q => (Q.1.1, Q.2.1) ∈ M

theorem mem_restrictPairs {S : Finset ι} {M : Finset (ι × ι)} {Q : S × S} :
    Q ∈ restrictPairs S M ↔ (Q.1.1, Q.2.1) ∈ M := by
  simp [restrictPairs]

theorem restrictPairs_extendPairs (S : Finset ι) (M : Finset (S × S)) :
    restrictPairs S (extendPairs S M) = M := by
  ext Q
  rw [mem_restrictPairs, mem_extendPairs]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨Q.1.2, Q.2.2⟩, h⟩⟩

theorem extendPairs_restrictPairs {S : Finset ι} {M : Finset (ι × ι)} (hM : PairsIn S M) :
    extendPairs S (restrictPairs S M) = M := by
  ext Q
  rw [mem_extendPairs]
  exact ⟨fun ⟨_, h⟩ => mem_restrictPairs.1 h, fun h => ⟨hM Q h, mem_restrictPairs.2 h⟩⟩

variable {e : ι → Item Symbol} {S : Finset ι} {M : Finset (ι × ι)}

theorem isMatching_restrictPairs {A : Set Symbol} (hM : PairsIn S M) :
    IsMatching A (fun s : S => e s) (restrictPairs S M) ↔ IsMatching A e M := by
  have hmem : ∀ Q (hQ : Q ∈ M),
      ((⟨Q.1, (hM Q hQ).1⟩, ⟨Q.2, (hM Q hQ).2⟩) : S × S) ∈ restrictPairs S M :=
    fun Q hQ => mem_restrictPairs.2 hQ
  constructor
  · intro h
    refine ⟨fun Q hQ => h.isPair _ (hmem Q hQ), fun Q hQ Q' hQ' hQQ' => ?_,
      fun Q hQ Q' hQ' hQQ' => ?_⟩
    · have := h.fst_inj _ (hmem Q hQ) _ (hmem Q' hQ') (Subtype.ext hQQ')
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
      exact Prod.ext this.1 this.2
    · have := h.snd_inj _ (hmem Q hQ) _ (hmem Q' hQ') (Subtype.ext hQQ')
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
      exact Prod.ext this.1 this.2
  · intro h
    refine ⟨fun Q hQ => h.isPair _ (mem_restrictPairs.1 hQ), fun Q hQ Q' hQ' hQQ' => ?_,
      fun Q hQ Q' hQ' hQQ' => ?_⟩
    · have := h.fst_inj _ (mem_restrictPairs.1 hQ) _ (mem_restrictPairs.1 hQ')
        (congrArg Subtype.val hQQ')
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (Subtype.ext this.1) (Subtype.ext this.2)
    · have := h.snd_inj _ (mem_restrictPairs.1 hQ) _ (mem_restrictPairs.1 hQ')
        (congrArg Subtype.val hQQ')
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (Subtype.ext this.1) (Subtype.ext this.2)

theorem mem_equations_restrictPairs (hM : PairsIn S M) {q : Equation Symbol} :
    q ∈ equations (fun s : S => e s) (restrictPairs S M) ↔ q ∈ equations e M := by
  simp only [mem_equations]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨_, mem_restrictPairs.1 hQ, rfl⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨(⟨Q.1, (hM Q hQ).1⟩, ⟨Q.2, (hM Q hQ).2⟩), mem_restrictPairs.2 hQ, rfl⟩

theorem solvable_restrictPairs (hM : PairsIn S M) :
    Solvable (fun s : S => e s) (restrictPairs S M) ↔ Solvable e M := by
  simp only [Solvable, solves_congr_mem (fun q => mem_equations_restrictPairs hM)]

omit [DecidableEq ι] in
theorem PairsIn.mem_support {S : Finset ι} {M : Finset (ι × ι)} [DecidableEq ι] (hM : PairsIn S M)
    {i : ι} (hi : i ∈ support M) : i ∈ S := by
  obtain ⟨Q, hQ, h | h⟩ := Contraction.mem_support.1 hi
  · exact h ▸ (hM Q hQ).1
  · exact h ▸ (hM Q hQ).2

theorem mem_support_restrictPairs (hM : PairsIn S M) {s : S} :
    s ∈ support (restrictPairs S M) ↔ s.1 ∈ support M := by
  rw [Contraction.mem_support, Contraction.mem_support]
  constructor
  · rintro ⟨Q, hQ, h | h⟩
    · exact ⟨_, mem_restrictPairs.1 hQ, .inl (congrArg Subtype.val h)⟩
    · exact ⟨_, mem_restrictPairs.1 hQ, .inr (congrArg Subtype.val h)⟩
  · rintro ⟨Q, hQ, h | h⟩
    · exact ⟨(⟨Q.1, (hM Q hQ).1⟩, ⟨Q.2, (hM Q hQ).2⟩), mem_restrictPairs.2 hQ,
        .inl (Subtype.ext h)⟩
    · exact ⟨(⟨Q.1, (hM Q hQ).1⟩, ⟨Q.2, (hM Q hQ).2⟩), mem_restrictPairs.2 hQ,
        .inr (Subtype.ext h)⟩

/-- Every literal on `A` at a position of `S` is in a pair of `M` (Definition 2.6). -/
def IsClosedOn (A : Set Symbol) (e : ι → Item Symbol) (S : Finset ι) (M : Finset (ι × ι)) :
    Prop :=
  ∀ i ∈ S, IsLiteralOn A (e i) → i ∈ support M

theorem isClosed_restrictPairs {A : Set Symbol} (hM : PairsIn S M) :
    IsClosed A (fun s : S => e s) (restrictPairs S M) ↔ IsClosedOn A e S M := by
  simp only [IsClosed, IsClosedOn, mem_support_restrictPairs hM, Subtype.forall]

/-- The contraction of the configuration of the positions of `S` along the pairs `M`. -/
noncomputable def residualOn (e : ι → Item Symbol) (S : Finset ι) (M : Finset (ι × ι)) :
    Configuration Symbol :=
  residual (fun s : S => e s) (restrictPairs S M)

theorem residualOn_empty : residualOn e S ∅ = ofFamily fun s : S => e s := by
  rw [residualOn, show restrictPairs S (∅ : Finset (ι × ι)) = ∅ by ext; simp [restrictPairs],
    residual_empty]

end Restrict

/-! ## Changing the positions and renaming the items -/

section Image

variable {ι κ : Type*} [DecidableEq κ] {e : ι → Item Symbol}
  {e' : κ → Item Symbol} {S : Finset ι} {M : Finset (ι × ι)} {F : ι → κ}

/-- Pairs carried along a map of positions. -/
def imagePairs (F : ι → κ) (M : Finset (ι × ι)) : Finset (κ × κ) :=
  M.image fun Q => (F Q.1, F Q.2)

theorem mem_imagePairs {Q' : κ × κ} : Q' ∈ imagePairs F M ↔ ∃ Q ∈ M, (F Q.1, F Q.2) = Q' := by
  rw [imagePairs, Finset.mem_image]

theorem pairsIn_imagePairs (hM : PairsIn S M) : PairsIn (S.image F) (imagePairs F M) := by
  intro Q' hQ'
  obtain ⟨Q, hQ, rfl⟩ := mem_imagePairs.1 hQ'
  exact ⟨Finset.mem_image_of_mem F (hM Q hQ).1, Finset.mem_image_of_mem F (hM Q hQ).2⟩

/-- A set of positions and its image under a map injective on it. -/
noncomputable def imageEquiv (hF : Set.InjOn F S) : S ≃ S.image F :=
  Equiv.ofBijective (fun s => ⟨F s, Finset.mem_image_of_mem F s.2⟩)
    ⟨fun s t h => Subtype.ext (hF s.2 t.2 (congrArg Subtype.val h)), fun t => by
      obtain ⟨s, hs, h⟩ := Finset.mem_image.1 t.2
      exact ⟨⟨s, hs⟩, Subtype.ext h⟩⟩

@[simp] theorem imageEquiv_apply (hF : Set.InjOn F S) (s : S) :
    (imageEquiv hF s : κ) = F s := rfl

theorem restrictPairs_imagePairs [DecidableEq ι] (hF : Set.InjOn F S) (hM : PairsIn S M) :
    restrictPairs (S.image F) (imagePairs F M) = mapPairs (imageEquiv hF) (restrictPairs S M) := by
  ext ⟨q₁, q₂⟩
  obtain ⟨a, rfl⟩ := (imageEquiv hF).surjective q₁
  obtain ⟨b, rfl⟩ := (imageEquiv hF).surjective q₂
  rw [mem_mapPairs (P := (a, b)), mem_restrictPairs, mem_restrictPairs, mem_imagePairs]
  simp only [imageEquiv_apply]
  constructor
  · rintro ⟨Q, hQ, h⟩
    simp only [Prod.mk.injEq] at h
    have h₁ := hF (hM Q hQ).1 a.2 h.1
    have h₂ := hF (hM Q hQ).2 b.2 h.2
    rw [← h₁, ← h₂]
    exact hQ
  · intro h
    exact ⟨_, h, rfl⟩

variable {σ : Equiv.Perm ℕ}

theorem imageEquiv_item (hF : Set.InjOn F S) (he : ∀ i ∈ S, e' (F i) = (e i).rename σ)
    (s : S) : (fun t : S.image F => e' t) (imageEquiv hF s) = ((fun s : S => e s) s).rename σ :=
  he s s.2

theorem isClosed_mapPairs {ι' κ' : Type*} [DecidableEq ι'] [DecidableEq κ'] {e₀ : ι' → Item Symbol}
    {e₀' : κ' → Item Symbol} {β : ι' ≃ κ'} (h : ∀ i, e₀' (β i) = (e₀ i).rename σ) {A : Set Symbol}
    {M₀ : Finset (ι' × ι')} : IsClosed A e₀' (mapPairs β M₀) ↔ IsClosed A e₀ M₀ := by
  unfold IsClosed
  constructor
  · intro hc i hi
    have := hc (β i) (by rw [h i, isLiteralOn_rename]; exact hi)
    rwa [mem_support_mapPairs] at this
  · intro hc j hj
    obtain ⟨i, rfl⟩ := β.surjective j
    rw [h i, isLiteralOn_rename] at hj
    rw [mem_support_mapPairs]
    exact hc i hj

variable (hF : Set.InjOn F S) (he : ∀ i ∈ S, e' (F i) = (e i).rename σ) (hM : PairsIn S M)
include hF he hM

theorem isMatching_imagePairs {A : Set Symbol} :
    IsMatching A e' (imagePairs F M) ↔ IsMatching A e M := by
  classical
  rw [← isMatching_restrictPairs (pairsIn_imagePairs hM), restrictPairs_imagePairs hF hM,
    isMatching_mapPairs (imageEquiv_item hF he), isMatching_restrictPairs hM]

theorem solvable_imagePairs : Solvable e' (imagePairs F M) ↔ Solvable e M := by
  classical
  rw [← solvable_restrictPairs (pairsIn_imagePairs hM), restrictPairs_imagePairs hF hM,
    solvable_mapPairs (imageEquiv_item hF he), solvable_restrictPairs hM]

theorem isClosedOn_imagePairs [DecidableEq ι] {A : Set Symbol} :
    IsClosedOn A e' (S.image F) (imagePairs F M) ↔ IsClosedOn A e S M := by
  rw [← isClosed_restrictPairs (pairsIn_imagePairs hM), restrictPairs_imagePairs hF hM,
    isClosed_mapPairs (imageEquiv_item hF he), isClosed_restrictPairs hM]

theorem residualOn_imagePairs [DecidableEq ι] (hs : Solvable e M) :
    residualOn e' (S.image F) (imagePairs F M) = residualOn e S M := by
  rw [residualOn, restrictPairs_imagePairs hF hM,
    residual_mapPairs (imageEquiv_item hF he) ((solvable_restrictPairs hM).2 hs)]
  rfl

end Image

/-! ## Lemma 2.9 for two sets of positions -/

section SumPairs

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {M₁ : Finset (ι × ι)} {M₂ : Finset (κ × κ)}

theorem inl_inl_mem_sumPairs {a b : ι} :
    ((.inl a, .inl b) : (ι ⊕ κ) × (ι ⊕ κ)) ∈ sumPairs M₁ M₂ ↔ (a, b) ∈ M₁ := by
  rw [mem_sumPairs]
  constructor
  · rintro (⟨P, hP, h⟩ | ⟨P, hP, h⟩)
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      rw [← h.1, ← h.2]
      exact hP
    · simp at h
  · intro h
    exact .inl ⟨(a, b), h, rfl⟩

theorem inr_inr_mem_sumPairs {a b : κ} :
    ((.inr a, .inr b) : (ι ⊕ κ) × (ι ⊕ κ)) ∈ sumPairs M₁ M₂ ↔ (a, b) ∈ M₂ := by
  rw [mem_sumPairs]
  constructor
  · rintro (⟨P, hP, h⟩ | ⟨P, hP, h⟩)
    · simp at h
    · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
      rw [← h.1, ← h.2]
      exact hP
  · intro h
    exact .inr ⟨(a, b), h, rfl⟩

theorem inl_inr_not_mem_sumPairs {a : ι} {b : κ} :
    ((.inl a, .inr b) : (ι ⊕ κ) × (ι ⊕ κ)) ∉ sumPairs M₁ M₂ := by
  rw [mem_sumPairs]
  rintro (⟨P, hP, h⟩ | ⟨P, hP, h⟩) <;> simp at h

theorem inr_inl_not_mem_sumPairs {a : κ} {b : ι} :
    ((.inr a, .inl b) : (ι ⊕ κ) × (ι ⊕ κ)) ∉ sumPairs M₁ M₂ := by
  rw [mem_sumPairs]
  rintro (⟨P, hP, h⟩ | ⟨P, hP, h⟩) <;> simp at h

end SumPairs

section Union

variable {ι : Type*} [DecidableEq ι] {e : ι → Item Symbol} {S₁ S₂ : Finset ι}
  {M₁ M₂ : Finset (ι × ι)}

omit [DecidableEq ι] in
theorem fVarOf_apart (hdisj : ∀ x, (∃ i ∈ S₁, x ∈ (e i).vars) → ¬ ∃ i ∈ S₂, x ∈ (e i).vars) :
    ∀ x, FVarOf x (fun s : S₁ => e s) → ¬ FVarOf x (fun s : S₂ => e s) :=
  fun x ⟨s, hs⟩ ⟨t, ht⟩ => hdisj x ⟨s, s.2, hs⟩ ⟨t, t.2, ht⟩

theorem PairsIn.union (h₁ : PairsIn S₁ M₁) (h₂ : PairsIn S₂ M₂) :
    PairsIn (S₁ ∪ S₂) (M₁ ∪ M₂) := by
  intro Q hQ
  rcases Finset.mem_union.1 hQ with hQ | hQ
  · exact ⟨Finset.mem_union_left _ (h₁ Q hQ).1, Finset.mem_union_left _ (h₁ Q hQ).2⟩
  · exact ⟨Finset.mem_union_right _ (h₂ Q hQ).1, Finset.mem_union_right _ (h₂ Q hQ).2⟩

theorem restrictPairs_union (hS : Disjoint S₁ S₂) (h₁ : PairsIn S₁ M₁) (h₂ : PairsIn S₂ M₂) :
    restrictPairs (S₁ ∪ S₂) (M₁ ∪ M₂) =
      mapPairs (Equiv.Finset.union S₁ S₂ hS)
        (sumPairs (restrictPairs S₁ M₁) (restrictPairs S₂ M₂)) := by
  ext ⟨q₁, q₂⟩
  obtain ⟨a, rfl⟩ := (Equiv.Finset.union S₁ S₂ hS).surjective q₁
  obtain ⟨b, rfl⟩ := (Equiv.Finset.union S₁ S₂ hS).surjective q₂
  rw [mem_mapPairs (P := (a, b)), mem_restrictPairs, Finset.mem_union]
  have hn₁ : ∀ x ∈ S₁, x ∉ S₂ := fun x hx hx' => Finset.disjoint_left.1 hS hx hx'
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [Equiv.Finset.union_inl, Equiv.Finset.union_inr]
  · rw [inl_inl_mem_sumPairs, mem_restrictPairs]
    exact ⟨fun h => h.resolve_right fun h' => hn₁ _ a.2 (h₂ _ h').1, .inl⟩
  · simp only [inl_inr_not_mem_sumPairs, iff_false, not_or]
    exact ⟨fun h => hn₁ _ (h₁ _ h).2 b.2, fun h => hn₁ _ a.2 (h₂ _ h).1⟩
  · simp only [inr_inl_not_mem_sumPairs, iff_false, not_or]
    exact ⟨fun h => hn₁ _ (h₁ _ h).1 a.2, fun h => hn₁ _ b.2 (h₂ _ h).2⟩
  · rw [inr_inr_mem_sumPairs, mem_restrictPairs]
    exact ⟨fun h => h.resolve_left fun h' => hn₁ _ (h₁ _ h').1 a.2, .inr⟩

theorem union_item (hS : Disjoint S₁ S₂) (x : S₁ ⊕ S₂) :
    (fun t : (S₁ ∪ S₂ : Finset ι) => e t) (Equiv.Finset.union S₁ S₂ hS x) =
      (Sum.elim (fun s : S₁ => e s) (fun s : S₂ => e s) x).rename (1 : Equiv.Perm ℕ) := by
  rcases x with x | x <;>
    simp [Equiv.Finset.union_inl, Equiv.Finset.union_inr, Equiv.Perm.coe_one, Item.rename_id]

variable (hS : Disjoint S₁ S₂) (h₁ : PairsIn S₁ M₁) (h₂ : PairsIn S₂ M₂)
include hS h₁ h₂

theorem isMatching_union {A : Set Symbol} :
    IsMatching A e (M₁ ∪ M₂) ↔ IsMatching A e M₁ ∧ IsMatching A e M₂ := by
  rw [← isMatching_restrictPairs (h₁.union h₂), restrictPairs_union hS h₁ h₂,
    isMatching_mapPairs (union_item hS), isMatching_sumPairs, isMatching_restrictPairs h₁,
    isMatching_restrictPairs h₂]

theorem isClosedOn_union {A : Set Symbol} :
    IsClosedOn A e (S₁ ∪ S₂) (M₁ ∪ M₂) ↔ IsClosedOn A e S₁ M₁ ∧ IsClosedOn A e S₂ M₂ := by
  have hn : ∀ x ∈ S₁, x ∉ S₂ := fun x hx hx' => Finset.disjoint_left.1 hS hx hx'
  simp only [IsClosedOn, Finset.mem_union, mem_support_union]
  constructor
  · intro h
    refine ⟨fun i hi hA => ?_, fun i hi hA => ?_⟩
    · exact (h i (.inl hi) hA).resolve_right fun h' => hn i hi (h₂.mem_support h')
    · exact (h i (.inr hi) hA).resolve_left fun h' => hn i (h₁.mem_support h') hi
  · rintro ⟨h, h'⟩ i (hi | hi) hA
    · exact .inl (h i hi hA)
    · exact .inr (h' i hi hA)

variable (hdisj : ∀ x, (∃ i ∈ S₁, x ∈ (e i).vars) → ¬ ∃ i ∈ S₂, x ∈ (e i).vars)
include hdisj

theorem solvable_union : Solvable e (M₁ ∪ M₂) ↔ Solvable e M₁ ∧ Solvable e M₂ := by
  rw [← solvable_restrictPairs (h₁.union h₂), restrictPairs_union hS h₁ h₂,
    solvable_mapPairs (union_item hS), solvable_sumPairs (fVarOf_apart hdisj),
    solvable_restrictPairs h₁, solvable_restrictPairs h₂]

/-- **Lemma 2.9, on two sets of positions.** -/
theorem residualOn_union (hs₁ : Solvable e M₁) (hs₂ : Solvable e M₂) :
    residualOn e (S₁ ∪ S₂) (M₁ ∪ M₂) = residualOn e S₁ M₁ * residualOn e S₂ M₂ := by
  have hr₁ := (solvable_restrictPairs h₁).2 hs₁
  have hr₂ := (solvable_restrictPairs h₂).2 hs₂
  rw [residualOn, restrictPairs_union hS h₁ h₂, residual_mapPairs (union_item hS)
    ((solvable_sumPairs (fVarOf_apart hdisj)).2 ⟨hr₁, hr₂⟩),
    residual_sumPairs (fVarOf_apart hdisj) hr₁ hr₂]
  rfl

end Union

/-! ## Proposition 5.2 for the positions of a finite set -/

section Expectation

variable {ι : Type*} [DecidableEq ι]

open Classical in
/-- The closed solvable matchings on `A` between positions of `S`. -/
noncomputable def closedMatchingsOn (A : Set Symbol) (e : ι → Item Symbol) (S : Finset ι) :
    Finset (Finset (ι × ι)) :=
  (S ×ˢ S).powerset.filter fun M => IsMatching A e M ∧ Solvable e M ∧ IsClosedOn A e S M

theorem mem_closedMatchingsOn {A : Set Symbol} {e : ι → Item Symbol} {S : Finset ι}
    {M : Finset (ι × ι)} :
    M ∈ closedMatchingsOn A e S ↔
      PairsIn S M ∧ IsMatching A e M ∧ Solvable e M ∧ IsClosedOn A e S M := by
  classical
  simp only [closedMatchingsOn, Finset.mem_filter, Finset.mem_powerset]
  refine and_congr_left' ⟨fun h Q hQ => Finset.mem_product.1 (h hQ), fun h Q hQ =>
    Finset.mem_product.2 (h Q hQ)⟩

variable (k : Type*) [Field k] [CharZero k]

/-- **Proposition 5.2, on the positions of a finite set.** -/
theorem expectationMap_ofFamily_on (A : Set Symbol) (e : ι → Item Symbol) (S : Finset ι) :
    expectationMap k A (single (ofFamily fun s : S => e s) 1) =
      ∑ M ∈ closedMatchingsOn A e S, single (residualOn e S M) 1 := by
  classical
  rw [expectationMap_ofFamily]
  refine Finset.sum_nbij' (extendPairs S) (restrictPairs S) (fun M hM => ?_) (fun M hM => ?_)
    (fun M _ => restrictPairs_extendPairs S M) (fun M hM => ?_) (fun M _ => ?_)
  · obtain ⟨hM, hc⟩ := Finset.mem_filter.1 hM
    obtain ⟨hm, hs⟩ := mem_solvableMatchings.1 hM
    have hp := pairsIn_extendPairs S M
    rw [← restrictPairs_extendPairs S M] at hm hs hc
    exact mem_closedMatchingsOn.2 ⟨hp, (isMatching_restrictPairs hp).1 hm,
      (solvable_restrictPairs hp).1 hs, (isClosed_restrictPairs hp).1 hc⟩
  · obtain ⟨hp, hm, hs, hc⟩ := mem_closedMatchingsOn.1 hM
    exact Finset.mem_filter.2 ⟨mem_solvableMatchings.2 ⟨(isMatching_restrictPairs hp).2 hm,
      (solvable_restrictPairs hp).2 hs⟩, (isClosed_restrictPairs hp).2 hc⟩
  · exact extendPairs_restrictPairs (mem_closedMatchingsOn.1 hM).1
  · rw [residualOn, restrictPairs_extendPairs]

end Expectation

end Contraction
