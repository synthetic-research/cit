import TranscendentalSyntax.Execution.ResourceSplitWitness
import TranscendentalSyntax.Execution.GroundPairBasis

/-!
# Exact split execution relation and its representation cost

The output relation is the single full-prefix template. The lower
bound on finite flat representations holds without a fresh-alphabet
hypothesis (by the earlier two-test theorem).
-/
namespace TranscendentalSyntax
namespace ResourceScanner
namespace Split

open ResourceInteraction ResourceOverlay ResourceRepresentation FiniteUnification

def SplitGroundPairs (D : Nat) (s t : T) : Prop :=
  ∃ (δ : Interaction (SplitSource D)) (d : Nat) (x : Nat → Nat) (ρ : Nat → T),
    Order δ d x ∧ δ.Accepted (programme Subtype.val) selected .closed ∧
    ¬ Edge δ (x d) (x 0) ∧ Solves (δ.equations (programme Subtype.val)) ρ ∧
    (leftArg Subtype.val δ (x 0)).subst ρ = s ∧
    (rightArg Subtype.val δ (x d)).subst ρ = t ∧ holes s = 0 ∧ holes t = 0

theorem split_ground_exact (D : Nat) (s t : T) :
    SplitGroundPairs D s t ↔ TemplatePairs D s t := by
  constructor
  · rintro ⟨δ,d,x,ρ,ho,ha,hc,hs,h₁,h₂,hg,hg'⟩
    have hr := split_open_run ho ha hc ρ hs
    rw [h₁,h₂] at hr
    exact (ground_public_exact D s t).mp ⟨hr,hg,hg'⟩
  · intro ht
    obtain ⟨hr,hg,hg'⟩ := (ground_public_exact D s t).mpr ht
    obtain ⟨δ,d,x,ρ,ho,ha,hc,hs,h₁,h₂⟩ := split_word_witness D s t hr
    exact ⟨δ,d,x,ρ,ho,ha,hc,hs,h₁,h₂,hg,hg'⟩

def outputFlow (D : Nat) : Flow Sym := ⟨.a,.b,template D .enter,template D .done⟩

theorem output_flow_exact (D : Nat) (s t : T) :
    GroundPairs [outputFlow D] s t ↔ SplitGroundPairs D s t := by
  rw [split_ground_exact]
  constructor
  · rintro ⟨f,hf,ρ,hρ,hs,ht⟩
    have he := List.mem_singleton.mp hf
    subst f
    exact ⟨ρ,hρ,hs,ht⟩
  · rintro ⟨ρ,hρ,hs,ht⟩
    exact ⟨outputFlow D,by simp,ρ,hρ,hs,ht⟩

def flatRank (L : List (Flow Sym)) : Nat :=
  GroundBasis.pairRank (L.map fun f => (f.left,f.right))

theorem flow_le_rank (L : List (Flow Sym)) (f : Flow Sym) (hf : f ∈ L) :
    holes f.left ≤ flatRank L := by
  unfold flatRank GroundBasis.pairRank
  exact GroundBasis.measure_le_rank GroundBasis.leftHoles _
    (GroundBasis.pack (f.left,f.right))
    (List.mem_map.mpr ⟨(f.left,f.right),List.mem_map.mpr ⟨f,hf,rfl⟩,rfl⟩)

theorem flat_rank_le (L : List (Flow Sym)) (n : Nat)
    (h : ∀ f ∈ L, holes f.left ≤ n) : flatRank L ≤ n := by
  unfold flatRank GroundBasis.pairRank
  apply GroundBasis.rank_le
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
  exact h f hf

theorem output_rank (D : Nat) : flatRank [outputFlow D] = 2^D := by
  change max (holes (template D .enter)) 0 = 2^D
  rw [template_holes,Nat.max_zero]

theorem output_rank_minimal (D : Nat) (L : List (Flow Sym))
    (h : ∀ s t, GroundPairs L s t ↔ SplitGroundPairs D s t) :
    2^D ≤ flatRank L := by
  obtain ⟨f,hf,hcap⟩ := finite_representation_lower_bound D L
    (fun s t => (h s t).trans (split_ground_exact D s t))
  exact Nat.le_trans hcap (flow_le_rank L f hf)

theorem split_left (f : Flow Sym) : (splitFlow f).left = f.left := by
  unfold splitFlow
  split <;> rfl

theorem split_right (f : Flow Sym) : (splitFlow f).right = f.right := by
  unfold splitFlow
  split <;> rfl

theorem F_cap (D : Nat) (f : Flow Sym) (hf : f ∈ F D) :
    ResourceClosure.cappedRule 3 f.left f.right := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  rw [split_left,split_right]
  exact source_capped D g (List.mem_filter.mp hg).1

theorem G_cap (D : Nat) (f : Flow Sym) (hf : f ∈ G D) :
    ResourceClosure.cappedRule 1 f.left f.right := by
  simp only [G,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨trivial,trivial,fun _ => rfl,by decide,by decide⟩
  · have h := exit_capped D
    have hh : holes (exit D).left = 1 := by
      change holes (record D 0 .done (.var 0) (.symbol .stop)) = 1
      rw [← ResourceClosure.measure_ones 0]
      simp [measure_record,ResourceClosure.measure]
    exact ⟨h.1,h.2.1,h.2.2.1,by rw [hh]; exact Nat.le_refl _,by rw [← h.2.2.1.holes_eq,hh]; exact Nat.le_refl _⟩

theorem F_rank_bound (D : Nat) : flatRank (F D) ≤ 3 :=
  flat_rank_le _ _ (fun f hf => (F_cap D f hf).2.2.2.1)

theorem G_rank_bound (D : Nat) : flatRank (G D) ≤ 1 :=
  flat_rank_le _ _ (fun f hf => (G_cap D f hf).2.2.2.1)

/-- The same fixed caps on the two source operands allow arbitrarily
large minimal flat public rank after closing their common interface. -/
theorem amplification (D : Nat) :
    flatRank (F D) ≤ 3 ∧ flatRank (G D) ≤ 1 ∧
    flatRank [outputFlow D] = 2^D ∧
    (∀ s t, GroundPairs [outputFlow D] s t ↔ SplitGroundPairs D s t) ∧
    (∀ L : List (Flow Sym),
      (∀ s t, GroundPairs L s t ↔ SplitGroundPairs D s t) → 2^D ≤ flatRank L) :=
  ⟨F_rank_bound D,G_rank_bound D,output_rank D,output_flow_exact D,output_rank_minimal D⟩

end Split
end ResourceScanner
end TranscendentalSyntax
