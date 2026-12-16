import TranscendentalSyntaxMathlib.Lists.Families.Copies

/-!
# The exponential formula

The contraction paper at a38b294d, Section 6, the proof of Theorem 6.4: grouping the closed
solvable interactions by their components gives `E_A[e^{S_P}] = exp(Ex_A(P))`. The paper counts
isomorphism classes, with Lemma 6.8(2) and (3) (automorphisms and classes of disconnected
interactions). This module proves the identity on labelled instances instead, by the classical
proof of the exponential formula through derivatives:

* pointing at an instance weighted by its degree (Lemma 6.8(1), `degreeOf_smul_closedSum`), and
  numbering the instances of each part in order (`liftFin`, `splitEquiv`), gives, for the
  labelled sums `F` of the closed solvable matchings and `G` of the connected ones (Lemma 6.6),
  `d F_d = ∑_{d₁ + d₂ = d} d₁ G_{d₁} F_{d₂}` (`degree_smul_labelledSum`), that is `z F' = z G' F`;
* a series with constant coefficient `1` that solves this equation is `e^G`
  (`eq_seriesExp_of_coeff`).
-/

namespace Contraction

open TranscendentalSyntax Configuration PowerSeries
open MonoidAlgebra (single)

universe u v

variable {k : Type*} {Symbol : Type u} {I : Type v}

/-! ## Numbering positions -/

/-- The relabelling of instances along a map of positions `e : Fin m → Fin N`:
`(i, s) ↦ (i, e s)` for `s < m`. -/
def liftFin {m N : ℕ} (e : Fin m → Fin N) (v : I × ℕ) : I × ℕ :=
  (v.1, if h : v.2 < m then (e ⟨v.2, h⟩ : ℕ) else v.2)

theorem liftFin_apply {m N : ℕ} (e : Fin m → Fin N) (i : I) (s : Fin m) :
    liftFin e (i, (s : ℕ)) = (i, (e s : ℕ)) := by
  simp [liftFin]

theorem injOn_liftFin {m N : ℕ} {e : Fin m → Fin N} (he : Function.Injective e) (τ : Fin m → I) :
    Set.InjOn (liftFin e) (instancesOf τ : Set (I × ℕ)) := by
  intro v hv w hw h
  obtain ⟨s, rfl⟩ := mem_instancesOf.1 (Finset.mem_coe.1 hv)
  obtain ⟨s', rfl⟩ := mem_instancesOf.1 (Finset.mem_coe.1 hw)
  rw [liftFin_apply, liftFin_apply] at h
  rw [he (Fin.ext (Prod.ext_iff.1 h).2)]

theorem image_liftFin [DecidableEq I] {m N : ℕ} (e : Fin m ↪ Fin N) (σ : Fin N → I) :
    (instancesOf (σ ∘ e)).image (liftFin e) = (Finset.univ.map e).map (instanceAt σ) := by
  ext v
  rw [Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨s, rfl⟩ := mem_instancesOf.1 hw
    exact ⟨e s, Finset.mem_map_of_mem _ (Finset.mem_univ s), by rw [liftFin_apply]; rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 ht
    exact ⟨_, mem_instancesOf.2 ⟨s, rfl⟩, by rw [liftFin_apply]; rfl⟩

theorem powerset_map_eq {α β : Type*} (f : α ↪ β) (s : Finset α) :
    (s.map f).powerset = s.powerset.map (Finset.mapEmbedding f).toEmbedding := by
  ext B
  simp only [Finset.mem_powerset, Finset.mem_map, RelEmbedding.coe_toEmbedding,
    Finset.mapEmbedding_apply]
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 h
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact Finset.map_subset_map.2 hu

/-- The positions in `T` and those outside `T`, each numbered in increasing order. -/
noncomputable def splitEquiv {N : ℕ} (T : Finset (Fin N)) : Fin N ≃ Fin T.card ⊕ Fin Tᶜ.card :=
  (Equiv.sumCompl (· ∈ T)).symm.trans (Equiv.sumCongr (T.orderIsoOfFin rfl).symm.toEquiv
    ((Equiv.subtypeEquivRight fun _ => Finset.mem_compl.symm).trans
      (Tᶜ.orderIsoOfFin rfl).symm.toEquiv))

/-- The positions of `T`, in increasing order. -/
noncomputable def inside {N : ℕ} (T : Finset (Fin N)) : Fin T.card ↪ Fin N :=
  ⟨fun s => (splitEquiv T).symm (Sum.inl s), fun _ _ h =>
    Sum.inl_injective ((splitEquiv T).symm.injective h)⟩

/-- The positions outside `T`, in increasing order. -/
noncomputable def outside {N : ℕ} (T : Finset (Fin N)) : Fin Tᶜ.card ↪ Fin N :=
  ⟨fun s => (splitEquiv T).symm (Sum.inr s), fun _ _ h =>
    Sum.inr_injective ((splitEquiv T).symm.injective h)⟩

theorem inside_mem {N : ℕ} (T : Finset (Fin N)) (s : Fin T.card) : inside T s ∈ T := by
  simp [inside, splitEquiv]

theorem outside_mem {N : ℕ} (T : Finset (Fin N)) (s : Fin Tᶜ.card) : outside T s ∈ Tᶜ := by
  simp [outside, splitEquiv]

theorem map_inside {N : ℕ} (T : Finset (Fin N)) : Finset.univ.map (inside T) = T :=
  Finset.eq_of_subset_of_card_le (fun _ ht => by
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 ht
    exact inside_mem T s) (by simp)

theorem map_outside {N : ℕ} (T : Finset (Fin N)) : Finset.univ.map (outside T) = Tᶜ :=
  Finset.eq_of_subset_of_card_le (fun _ ht => by
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 ht
    exact outside_mem T s) (by simp)

theorem card_add_card_compl {N : ℕ} (T : Finset (Fin N)) : T.card + Tᶜ.card = N := by
  simp

theorem sum_split {M : Type*} [AddCommMonoid M] {N : ℕ} (T : Finset (Fin N)) (f : Fin N → M) :
    ∑ t, f t = ∑ s, f (inside T s) + ∑ s, f (outside T s) := by
  have h : ∑ s, f (inside T s) + ∑ s, f (outside T s) = ∑ u, f ((splitEquiv T).symm u) := by
    rw [Fintype.sum_sum_type]
    rfl
  rw [h]
  exact Fintype.sum_equiv (splitEquiv T) _ _ fun t => by rw [Equiv.symm_apply_apply]

theorem prod_split {M : Type*} [CommMonoid M] {N : ℕ} (T : Finset (Fin N)) (f : Fin N → M) :
    ∏ t, f t = (∏ s, f (inside T s)) * ∏ s, f (outside T s) := by
  have h : (∏ s, f (inside T s)) * ∏ s, f (outside T s) = ∏ u, f ((splitEquiv T).symm u) := by
    rw [Fintype.prod_sum_type]
    rfl
  rw [h]
  exact Fintype.prod_equiv (splitEquiv T) _ _ fun t => by rw [Equiv.symm_apply_apply]

/-- Gluing the values on `T` and outside `T`. -/
noncomputable def glue {N : ℕ} {β : Type*} (T : Finset (Fin N)) (σ₁ : Fin T.card → β)
    (σ₂ : Fin Tᶜ.card → β) : Fin N → β :=
  fun t => Sum.elim σ₁ σ₂ (splitEquiv T t)

theorem glue_inside {N : ℕ} {β : Type*} (T : Finset (Fin N)) (σ₁ : Fin T.card → β)
    (σ₂ : Fin Tᶜ.card → β) (s : Fin T.card) : glue T σ₁ σ₂ (inside T s) = σ₁ s := by
  change Sum.elim σ₁ σ₂ (splitEquiv T ((splitEquiv T).symm (Sum.inl s))) = σ₁ s
  rw [Equiv.apply_symm_apply, Sum.elim_inl]

theorem glue_outside {N : ℕ} {β : Type*} (T : Finset (Fin N)) (σ₁ : Fin T.card → β)
    (σ₂ : Fin Tᶜ.card → β) (s : Fin Tᶜ.card) : glue T σ₁ σ₂ (outside T s) = σ₂ s := by
  change Sum.elim σ₁ σ₂ (splitEquiv T ((splitEquiv T).symm (Sum.inr s))) = σ₂ s
  rw [Equiv.apply_symm_apply, Sum.elim_inr]

theorem glue_comp {N : ℕ} {β : Type*} (T : Finset (Fin N)) (σ : Fin N → β) :
    glue T (σ ∘ inside T) (σ ∘ outside T) = σ := by
  funext t
  simp only [glue]
  rcases h : splitEquiv T t with s | s
  · simp only [Sum.elim_inl, Function.comp_apply]
    congr 1
    change (splitEquiv T).symm (Sum.inl s) = t
    rw [← h, Equiv.symm_apply_apply]
  · simp only [Sum.elim_inr, Function.comp_apply]
    congr 1
    change (splitEquiv T).symm (Sum.inr s) = t
    rw [← h, Equiv.symm_apply_apply]

namespace Family

variable (P : Family k Symbol I)

/-- Splitting the positions at `T` turns the sequences of degree `d` into pairs of sequences of
degrees adding up to `d`. -/
theorem sum_sequences_split {β : Type*} [AddCommMonoid β] {N d : ℕ} (T : Finset (Fin N))
    (G : (Fin T.card → I) → (Fin Tᶜ.card → I) → β) :
    ∑ σ ∈ P.sequences N d, G (σ ∘ inside T) (σ ∘ outside T) =
      ∑ x ∈ Finset.antidiagonal d,
        ∑ σ₁ ∈ P.sequences T.card x.1, ∑ σ₂ ∈ P.sequences Tᶜ.card x.2, G σ₁ σ₂ := by
  classical
  let J := P.upTo d
  let S := ((Fintype.piFinset fun _ : Fin T.card => J) ×ˢ
    (Fintype.piFinset fun _ : Fin Tᶜ.card => J)).filter fun p =>
      ∑ s, P.degree (p.1 s) + ∑ s, P.degree (p.2 s) = d
  have h₁ : ∑ σ ∈ P.sequences N d, G (σ ∘ inside T) (σ ∘ outside T) = ∑ p ∈ S, G p.1 p.2 := by
    refine Finset.sum_nbij' (fun σ => (σ ∘ inside T, σ ∘ outside T)) (fun p => glue T p.1 p.2)
      (fun σ hσ => ?_) (fun p hp => ?_) (fun σ _ => glue_comp T σ) (fun p _ => ?_)
      (fun _ _ => rfl)
    · obtain ⟨hJ, hd⟩ := P.mem_sequencesIn.1 hσ
      simp only [S, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨⟨fun s => hJ _, fun s => hJ _⟩, ?_⟩
      rw [← hd, sum_split T]
      rfl
    · simp only [S, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp
      refine P.mem_sequencesIn.2 ⟨fun t => ?_, ?_⟩
      · simp only [glue]
        rcases splitEquiv T t with s | s
        · exact hp.1.1 s
        · exact hp.1.2 s
      · rw [sum_split T]
        simp only [glue_inside, glue_outside]
        exact hp.2
    · ext s
      · exact glue_inside T p.1 p.2 s
      · exact glue_outside T p.1 p.2 s
  have h₂ : ∀ x ∈ Finset.antidiagonal d,
      ∑ p ∈ S with (∑ s, P.degree (p.1 s), ∑ s, P.degree (p.2 s)) = x, G p.1 p.2 =
        ∑ σ₁ ∈ P.sequences T.card x.1, ∑ σ₂ ∈ P.sequences Tᶜ.card x.2, G σ₁ σ₂ := by
    intro x hx
    have hx₁ : P.upTo x.1 ⊆ J := fun i hi =>
      P.mem_upTo.2 ((P.mem_upTo.1 hi).trans (by rw [← Finset.mem_antidiagonal.1 hx]; omega))
    have hx₂ : P.upTo x.2 ⊆ J := fun i hi =>
      P.mem_upTo.2 ((P.mem_upTo.1 hi).trans (by rw [← Finset.mem_antidiagonal.1 hx]; omega))
    rw [← P.sequencesIn_eq hx₁, ← P.sequencesIn_eq hx₂, ← Finset.sum_product']
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_product, mem_sequencesIn, Fintype.mem_piFinset,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, -⟩, h₃, h₄⟩
      exact ⟨⟨h₁, h₃⟩, h₂, h₄⟩
    · rintro ⟨⟨h₁, h₃⟩, h₂, h₄⟩
      refine ⟨⟨⟨h₁, h₂⟩, ?_⟩, h₃, h₄⟩
      rw [h₃, h₄]
      exact Finset.mem_antidiagonal.1 hx
  rw [h₁, ← Finset.sum_fiberwise_of_maps_to (t := Finset.antidiagonal d)
    (g := fun p => (∑ s, P.degree (p.1 s), ∑ s, P.degree (p.2 s))) (fun p hp => by
      rw [Finset.mem_antidiagonal]
      exact (Finset.mem_filter.1 hp).2)]
  exact Finset.sum_congr rfl h₂

section Sums

variable [DecidableEq I] (A : Set Symbol)

omit [DecidableEq I] in
theorem degreeOf_instancesOf {N : ℕ} (σ : Fin N → I) :
    P.degreeOf (instancesOf σ) = ∑ t, P.degree (σ t) := by
  rw [degreeOf, instancesOf, Finset.sum_map]
  rfl

omit [DecidableEq I] in
theorem degreeOf_map_instanceAt {m N : ℕ} (e : Fin m ↪ Fin N) (σ : Fin N → I) :
    P.degreeOf ((Finset.univ.map e).map (instanceAt σ)) = P.degreeOf (instancesOf (σ ∘ e)) := by
  classical
  rw [← image_liftFin]
  exact degreeOf_image (injOn_liftFin e.injective _) fun _ _ => rfl

variable [Field k]

theorem closedSum_map_instanceAt {m N : ℕ} (e : Fin m ↪ Fin N) (σ : Fin N → I) :
    P.closedSum A ((Finset.univ.map e).map (instanceAt σ)) =
      P.closedSum A (instancesOf (σ ∘ e)) := by
  rw [← image_liftFin]
  exact closedSum_image A (injOn_liftFin e.injective _) fun _ _ => rfl

theorem connectedSum_map_instanceAt {m N : ℕ} (e : Fin m ↪ Fin N) (σ : Fin N → I) :
    P.connectedSum A ((Finset.univ.map e).map (instanceAt σ)) =
      P.connectedSum A (instancesOf (σ ∘ e)) := by
  rw [← image_liftFin]
  exact connectedSum_image A (injOn_liftFin e.injective _) fun _ _ => rfl

/-- **Lemma 6.8(1), labelled by positions.** `deg(V_σ) f(V_σ)` sums, over the sets `T` of
positions, `deg c f` of the parts of `σ` inside and outside `T`, each numbered in order. -/
theorem degreeOf_smul_closedSum_instancesOf {N : ℕ} (σ : Fin N → I) :
    P.degreeOf (instancesOf σ) • P.closedSum A (instancesOf σ) =
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powerset,
        P.degreeOf (instancesOf (σ ∘ inside T)) • (P.connectedSum A (instancesOf (σ ∘ inside T)) *
          P.closedSum A (instancesOf (σ ∘ outside T))) := by
  classical
  rw [P.degreeOf_smul_closedSum A, show instancesOf σ = Finset.univ.map (instanceAt σ) from rfl,
    powerset_map_eq, Finset.sum_map]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h₁ : (Finset.mapEmbedding (instanceAt σ)).toEmbedding T =
      (Finset.univ.map (inside T)).map (instanceAt σ) := by
    rw [map_inside]
    rfl
  have h₂ : Finset.univ.map (instanceAt σ) \ (Finset.mapEmbedding (instanceAt σ)).toEmbedding T =
      (Finset.univ.map (outside T)).map (instanceAt σ) := by
    rw [map_outside, Finset.compl_eq_univ_sdiff, Finset.map_sdiff]
    rfl
  rw [h₂, h₁, closedSum_map_instanceAt, connectedSum_map_instanceAt, degreeOf_map_instanceAt]

theorem sum_sequences_term {N d : ℕ} (T : Finset (Fin N)) :
    ∑ σ ∈ P.sequences N d, (∏ t, P.weight (σ t)) •
        (P.degreeOf (instancesOf (σ ∘ inside T)) • (P.connectedSum A (instancesOf (σ ∘ inside T)) *
          P.closedSum A (instancesOf (σ ∘ outside T)))) =
      ∑ x ∈ Finset.antidiagonal d, (x.1 : k) • (P.sequenceSum (P.connectedSum A) T.card x.1 *
        P.sequenceSum (P.closedSum A) Tᶜ.card x.2) := by
  have hG := P.sum_sequences_split (d := d) T
    (fun (σ₁ : Fin T.card → I) (σ₂ : Fin Tᶜ.card → I) =>
      ((∏ s, P.weight (σ₁ s)) * ∏ s, P.weight (σ₂ s)) • (P.degreeOf (instancesOf σ₁) •
        (P.connectedSum A (instancesOf σ₁) * P.closedSum A (instancesOf σ₂))))
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) (hG.trans ?_)
  · rw [prod_split T]
    rfl
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [sequenceSum, sequenceSum, Finset.sum_mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ₁ hσ₁ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    rw [P.degreeOf_instancesOf, P.mem_sequences.1 hσ₁, smul_mul_smul_comm,
      Nat.cast_smul_eq_nsmul, smul_comm]

/-- **The exponential formula, for sequences of `N` indices.** -/
theorem degree_smul_sequenceSum (N d : ℕ) :
    (d : k) • P.sequenceSum (P.closedSum A) N d =
      ∑ N₁ ∈ Finset.range (N + 1), (N.choose N₁ : k) • ∑ x ∈ Finset.antidiagonal d,
        (x.1 : k) • (P.sequenceSum (P.connectedSum A) N₁ x.1 *
          P.sequenceSum (P.closedSum A) (N - N₁) x.2) := by
  classical
  calc (d : k) • P.sequenceSum (P.closedSum A) N d
      = ∑ σ ∈ P.sequences N d, (∏ t, P.weight (σ t)) •
          (P.degreeOf (instancesOf σ) • P.closedSum A (instancesOf σ)) := by
        rw [sequenceSum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        rw [P.degreeOf_instancesOf, P.mem_sequences.1 hσ, smul_comm, Nat.cast_smul_eq_nsmul]
    _ = ∑ T ∈ (Finset.univ : Finset (Fin N)).powerset, ∑ σ ∈ P.sequences N d,
          (∏ t, P.weight (σ t)) • (P.degreeOf (instancesOf (σ ∘ inside T)) •
            (P.connectedSum A (instancesOf (σ ∘ inside T)) *
              P.closedSum A (instancesOf (σ ∘ outside T)))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [P.degreeOf_smul_closedSum_instancesOf A, Finset.smul_sum]
    _ = ∑ T ∈ (Finset.univ : Finset (Fin N)).powerset, (fun m => ∑ x ∈ Finset.antidiagonal d,
          (x.1 : k) • (P.sequenceSum (P.connectedSum A) m x.1 *
            P.sequenceSum (P.closedSum A) (N - m) x.2)) T.card := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [P.sum_sequences_term A T]
        have h : Tᶜ.card = N - T.card := by
          have := card_add_card_compl T
          omega
        rw [h]
    _ = _ := by
        have key := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin N)))
          (fun m => ∑ x ∈ Finset.antidiagonal d, (x.1 : k) •
            (P.sequenceSum (P.connectedSum A) m x.1 * P.sequenceSum (P.closedSum A) (N - m) x.2))
        rw [Finset.card_univ, Fintype.card_fin] at key
        refine key.trans (Finset.sum_congr rfl fun N₁ _ => ?_)
        rw [Nat.cast_smul_eq_nsmul]

end Sums

end Family

/-! ## Collecting the lengths -/

theorem sum_range_sum_range_sub {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M) {d₁ d₂ : ℕ}
    (hg : ∀ N₁ N₂, (d₁ < N₁ ∨ d₂ < N₂) → g N₁ N₂ = 0) :
    ∑ N ∈ Finset.range (d₁ + d₂ + 1), ∑ N₁ ∈ Finset.range (N + 1), g N₁ (N - N₁) =
      ∑ N₁ ∈ Finset.range (d₁ + 1), ∑ N₂ ∈ Finset.range (d₂ + 1), g N₁ N₂ := by
  have h₁ : ∑ N ∈ Finset.range (d₁ + d₂ + 1), ∑ N₁ ∈ Finset.range (N + 1), g N₁ (N - N₁) =
      ∑ N ∈ Finset.range (d₁ + d₂ + 1), ∑ p ∈ Finset.antidiagonal N, g p.1 p.2 :=
    Finset.sum_congr rfl fun N _ => (Finset.Nat.sum_antidiagonal_eq_sum_range_succ g N).symm
  rw [h₁, Finset.sum_sigma', ← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun p _ _ => p.2) (fun p hp hne => ?_) (fun p hp _ q hq _ h => ?_)
    (fun q hq hne => ?_) (fun _ _ _ => rfl)
  · obtain ⟨-, hp⟩ := Finset.mem_sigma.1 hp
    have h := Finset.mem_antidiagonal.1 hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    by_contra h'
    exact hne (hg _ _ (by omega))
  · obtain ⟨-, hp⟩ := Finset.mem_sigma.1 hp
    obtain ⟨-, hq⟩ := Finset.mem_sigma.1 hq
    have h₁ := Finset.mem_antidiagonal.1 hp
    have h₂ := Finset.mem_antidiagonal.1 hq
    rw [h] at h₁
    exact Sigma.ext (h₁.symm.trans h₂) (heq_of_eq h)
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2
      (show q.1 + q.2 < d₁ + d₂ + 1 by omega), Finset.mem_antidiagonal.2 rfl⟩, hne, rfl⟩

theorem inv_factorial_mul_choose [Field k] [CharZero k] {N N₁ : ℕ} (h : N₁ ≤ N) :
    (N.factorial : k)⁻¹ * (N.choose N₁ : k) =
      (N₁.factorial : k)⁻¹ * ((N - N₁).factorial : k)⁻¹ := by
  have h' : ((N.choose N₁ : ℕ) : k) * (N₁.factorial : k) * ((N - N₁).factorial : k) =
      (N.factorial : k) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have h₁ : (N₁.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h₂ : ((N - N₁).factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hC : ((N.choose N₁ : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos h).ne'
  rw [← h', inv_mul_eq_iff_eq_mul₀ (mul_ne_zero (mul_ne_zero hC h₁) h₂)]
  field_simp

namespace Family

variable (P : Family k Symbol I) [DecidableEq I] (A : Set Symbol) [Field k] [CharZero k]

/-- **The exponential formula, labelled.** For the labelled sums `F` of the closed solvable
matchings and `G` of the connected ones, `d F_d = ∑_{d₁ + d₂ = d} d₁ G_{d₁} F_{d₂}`. -/
theorem degree_smul_labelledSum (d : ℕ) :
    (d : k) • P.labelledSum (P.closedSum A) d =
      ∑ x ∈ Finset.antidiagonal d, (x.1 : k) • (P.labelledSum (P.connectedSum A) x.1 *
        P.labelledSum (P.closedSum A) x.2) := by
  let g : ℕ × ℕ → ℕ → ℕ → ConfigurationAlgebra k Symbol := fun x N₁ N₂ =>
    ((N₁.factorial : k)⁻¹ * (N₂.factorial : k)⁻¹) •
      (P.sequenceSum (P.connectedSum A) N₁ x.1 * P.sequenceSum (P.closedSum A) N₂ x.2)
  calc (d : k) • P.labelledSum (P.closedSum A) d
      = ∑ N ∈ Finset.range (d + 1), ∑ x ∈ Finset.antidiagonal d,
          (x.1 : k) • ∑ N₁ ∈ Finset.range (N + 1), g x N₁ (N - N₁) := by
        rw [labelledSum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun N _ => ?_
        rw [smul_comm, P.degree_smul_sequenceSum A, Finset.smul_sum]
        have h : ∀ N₁ ∈ Finset.range (N + 1), (N.factorial : k)⁻¹ • ((N.choose N₁ : k) •
            ∑ x ∈ Finset.antidiagonal d, (x.1 : k) • (P.sequenceSum (P.connectedSum A) N₁ x.1 *
              P.sequenceSum (P.closedSum A) (N - N₁) x.2)) =
            ∑ x ∈ Finset.antidiagonal d, (x.1 : k) • g x N₁ (N - N₁) := by
          intro N₁ hN₁
          rw [smul_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [smul_comm, inv_factorial_mul_choose (Nat.lt_succ_iff.1 (Finset.mem_range.1 hN₁))]
        rw [Finset.sum_congr rfl h, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.smul_sum]
    _ = ∑ x ∈ Finset.antidiagonal d, (x.1 : k) •
          ∑ N ∈ Finset.range (x.1 + x.2 + 1), ∑ N₁ ∈ Finset.range (N + 1), g x N₁ (N - N₁) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_antidiagonal.1 hx, Finset.smul_sum]
    _ = _ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sum_range_sum_range_sub (g x) fun N₁ N₂ h => ?_, labelledSum, labelledSum,
          Finset.sum_mul_sum]
        · congr 1
          refine Finset.sum_congr rfl fun N₁ _ => Finset.sum_congr rfl fun N₂ _ => ?_
          rw [smul_mul_smul_comm]
        · rcases h with h | h
          · simp only [g, P.sequenceSum_eq_zero _ h, zero_mul, smul_zero]
          · simp only [g, P.sequenceSum_eq_zero _ h, mul_zero, smul_zero]

end Family

/-! ## Solutions of `z F' = z G' F` -/

theorem coeff_X_mul_derivative {B : Type*} [CommRing B] (f : PowerSeries B) (d : ℕ) :
    coeff d (X * d⁄dX f) = (d : B) * coeff d f := by
  rcases d with _ | d
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative, mul_comm]
    push_cast
    ring

/-- **The exponential as the solution of `z F' = z G' F`.** A series with constant
coefficient `1` whose coefficients satisfy `d F_d = ∑_{d₁ + d₂ = d} d₁ G_{d₁} F_{d₂}` is
`e^G`. -/
theorem eq_seriesExp_of_coeff {B : Type*} [CommRing B] [Algebra ℚ B] {F G : PowerSeries B}
    (hG : constantCoeff G = 0) (hF : constantCoeff F = 1)
    (h : ∀ d : ℕ, (d : B) * coeff d F =
      ∑ x ∈ Finset.antidiagonal d, ((x.1 : B) * coeff x.1 G) * coeff x.2 F) :
    F = seriesExp G := by
  have hE : ∀ d : ℕ, (d : B) * coeff d (seriesExp G) =
      ∑ x ∈ Finset.antidiagonal d, ((x.1 : B) * coeff x.1 G) * coeff x.2 (seriesExp G) := by
    intro d
    have := congrArg (fun f => coeff d (X * f)) (derivative_seriesExp hG)
    rw [coeff_X_mul_derivative, show X * (seriesExp G * d⁄dX G) = (X * d⁄dX G) * seriesExp G by
      ring, coeff_mul] at this
    rw [this]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_X_mul_derivative]
  refine PowerSeries.ext fun d => ?_
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases d with _ | d
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hF,
        constantCoeff_seriesExp hG]
    · have hsum : ∑ x ∈ Finset.antidiagonal (d + 1), ((x.1 : B) * coeff x.1 G) * coeff x.2 F =
          ∑ x ∈ Finset.antidiagonal (d + 1),
            ((x.1 : B) * coeff x.1 G) * coeff x.2 (seriesExp G) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rcases Nat.eq_zero_or_pos x.1 with h0 | h0
        · rw [h0, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
        · rw [ih x.2 (by have := Finset.mem_antidiagonal.1 hx; omega)]
      have key : ((d + 1 : ℕ) : B) * coeff (d + 1) F =
          ((d + 1 : ℕ) : B) * coeff (d + 1) (seriesExp G) := by
        rw [h, hE, hsum]
      have hu : IsUnit ((d + 1 : ℕ) : B) := by
        rw [← map_natCast (algebraMap ℚ B)]
        exact (IsUnit.mk0 _ (by positivity)).map _
      exact hu.mul_left_cancel key


end Contraction
