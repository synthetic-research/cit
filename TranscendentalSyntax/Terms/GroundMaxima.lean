import TranscendentalSyntax.Terms.GroundBasis

/-!
# Maximal variants and intrinsic rank

A finite preorder has a maximal element above each member. Here the
preorder is substitution instantiation. We avoid choosing arbitrary
variable names for representatives: uniqueness is modulo mutual
instantiation, and the rank is independent of that choice.
-/
namespace TranscendentalSyntax
namespace GroundBasis

open ResourceOverlay
universe v
variable {Symbol : Type v}

def Maximal (L : List (Term Symbol)) (s : Term Symbol) : Prop :=
  s ∈ L ∧ ∀ t ∈ L, Instance s t → Instance t s

theorem maximal_above (L : List (Term Symbol)) (s : Term Symbol) (hs : s ∈ L) :
    ∃ t, Maximal L t ∧ Instance s t := by
  classical
  induction L generalizing s with
  | nil => cases hs
  | cons a L ih =>
    by_cases h : ∃ b ∈ L, Instance s b
    · obtain ⟨b,hb,hsb⟩ := h
      obtain ⟨t,ht,hbt⟩ := ih b hb
      have hst := hsb.trans hbt
      by_cases ha : Instance t a
      · by_cases hat : Instance a t
        · refine ⟨t,⟨List.mem_cons.mpr (Or.inr ht.1),?_⟩,hst⟩
          intro u hu htu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hat
          · exact ht.2 u hu htu
        · refine ⟨a,⟨by simp,?_⟩,hst.trans ha⟩
          intro u hu hau
          rcases List.mem_cons.mp hu with rfl | hu
          · exact Instance.refl _
          · exact False.elim (hat (hau.trans (ht.2 u hu (ha.trans hau))))
      · refine ⟨t,⟨List.mem_cons.mpr (Or.inr ht.1),?_⟩,hst⟩
        intro u hu htu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact False.elim (ha htu)
        · exact ht.2 u hu htu
    · have he : s = a := by
        rcases List.mem_cons.mp hs with he | hs'
        · exact he
        · exact False.elim (h ⟨s,hs',Instance.refl s⟩)
      subst s
      refine ⟨a,⟨by simp,?_⟩,Instance.refl _⟩
      intro u hu hau
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Instance.refl _
      · exact False.elim (h ⟨u,hu,hau⟩)

noncomputable def maxima (L : List (Term Symbol)) : List (Term Symbol) := by
  classical
  exact L.filter (fun s => decide (Maximal L s))

theorem mem_maxima (L : List (Term Symbol)) (s : Term Symbol) :
    s ∈ maxima L ↔ Maximal L s := by
  classical
  constructor
  · intro h
    have he := (List.mem_filter.mp h).2
    exact of_decide_eq_true he
  · intro h
    exact List.mem_filter.mpr ⟨h.1,decide_eq_true h⟩

theorem maxima_equivalent (L : List (Term Symbol)) : Equivalent L (maxima L) := by
  intro x
  constructor
  · rintro ⟨hg,s,hs,hxs⟩
    obtain ⟨t,ht,hst⟩ := maximal_above L s hs
    exact ⟨hg,t,(mem_maxima L t).mpr ht,hxs.trans hst⟩
  · rintro ⟨hg,s,hs,hxs⟩
    exact ⟨hg,s,((mem_maxima L s).mp hs).1,hxs⟩

def SameVariants (L K : List (Term Symbol)) : Prop :=
  (∀ s ∈ L, ∃ t ∈ K, Variant s t) ∧ (∀ t ∈ K, ∃ s ∈ L, Variant s t)

theorem maximal_match (L K : List (Term Symbol))
    (h : ∀ s ∈ L, ∃ t ∈ K, Instance s t)
    (h' : ∀ t ∈ K, ∃ s ∈ L, Instance t s)
    (s : Term Symbol) (hs : Maximal L s) :
    ∃ t, Maximal K t ∧ Variant s t := by
  obtain ⟨t,ht,hst⟩ := h s hs.1
  obtain ⟨t',ht',htt'⟩ := maximal_above K t ht
  obtain ⟨s',hs',hts⟩ := h' t' ht'.1
  have hst' := hst.trans htt'
  exact ⟨t',ht',hst',hts.trans (hs.2 s' hs' (hst'.trans hts))⟩

theorem equivalent_iff_maxima (fresh : FreshSupply Symbol) (L K : List (Term Symbol)) :
    Equivalent L K ↔ SameVariants (maxima L) (maxima K) := by
  constructor
  · intro h
    have h₁ := (cover_iff fresh L K).mp (fun x => (h x).mp)
    have h₂ := (cover_iff fresh K L).mp (fun x => (h x).mpr)
    constructor
    · intro s hs
      obtain ⟨t,ht,hv⟩ := maximal_match L K h₁ h₂ s ((mem_maxima L s).mp hs)
      exact ⟨t,(mem_maxima K t).mpr ht,hv⟩
    · intro t ht
      obtain ⟨s,hs,hv⟩ := maximal_match K L h₂ h₁ t ((mem_maxima K t).mp ht)
      exact ⟨s,(mem_maxima L s).mpr hs,hv.2,hv.1⟩
  · intro h x
    rw [maxima_equivalent L x,maxima_equivalent K x]
    constructor
    · rintro ⟨hg,s,hs,hxs⟩
      obtain ⟨t,ht,hv⟩ := h.1 s hs
      exact ⟨hg,t,ht,hxs.trans hv.1⟩
    · rintro ⟨hg,t,ht,hxt⟩
      obtain ⟨s,hs,hv⟩ := h.2 t ht
      exact ⟨hg,s,hs,hxt.trans hv.2⟩

def rank (measure : Term Symbol → Nat) : List (Term Symbol) → Nat
  | [] => 0
  | s::L => max (measure s) (rank measure L)

theorem measure_le_rank (measure : Term Symbol → Nat) (L : List (Term Symbol))
    (s : Term Symbol) (hs : s ∈ L) : measure s ≤ rank measure L := by
  induction L with
  | nil => cases hs
  | cons t L ih =>
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hs) (Nat.le_max_right _ _)

theorem rank_le (measure : Term Symbol → Nat) (L : List (Term Symbol)) (n : Nat)
    (h : ∀ s ∈ L, measure s ≤ n) : rank measure L ≤ n := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons t L ih =>
    exact Nat.max_le.mpr ⟨h t (by simp),ih (fun s hs => h s (List.mem_cons.mpr (Or.inr hs)))⟩

/-- The maximal basis attains the minimum of the maximum resource
measure over all finite ground-equivalent lists. Any measure invariant
under mutual substitution instances is permitted. -/
theorem rank_minimal (fresh : FreshSupply Symbol) (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (L K : List (Term Symbol)) (h : Equivalent L K) :
    rank measure (maxima L) ≤ rank measure K := by
  apply rank_le
  intro s hs
  have hv := (equivalent_iff_maxima fresh L K).mp h
  obtain ⟨t,ht,hst⟩ := hv.1 s hs
  rw [hinv s t hst]
  exact measure_le_rank measure K t ((mem_maxima K t).mp ht).1

theorem rank_invariant (fresh : FreshSupply Symbol) (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (L K : List (Term Symbol)) (h : Equivalent L K) :
    rank measure (maxima L) = rank measure (maxima K) := by
  apply Nat.le_antisymm
  · exact rank_minimal fresh measure hinv L (maxima K)
      (fun x => (h x).trans (maxima_equivalent K x))
  · exact rank_minimal fresh measure hinv K (maxima L)
      (fun x => (h x).symm.trans (maxima_equivalent L x))

end GroundBasis
end TranscendentalSyntax
