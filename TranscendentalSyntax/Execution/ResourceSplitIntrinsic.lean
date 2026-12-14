import TranscendentalSyntax.Execution.ResourceSplitOperandRank
import TranscendentalSyntax.Execution.ResourceSplitComposition

/-!
# Labelled basis and actual source support

Packed patterns are only a proof device. A labelled ground pair
is exactly a ground instance of the corresponding canonical
two-literal source clause.
-/
namespace TranscendentalSyntax
namespace ResourceScanner
namespace Split

open ResourceInteraction GroundBasis
universe v

theorem flow_ground_language (L : List (Flow Sym)) (f : Flow Sym) :
    GroundSemantics.SourceGroundSupport (operand L) f.clause ↔
      Language (L.map packFlow) (packFlow f) := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨ρ,hρ,hperm⟩ := (GroundSemantics.ground_instance_iff .stop _ _).mp hi
    let g := i.val
    change (g.clause.subst ρ).Perm f.clause at hperm
    have h₁ : Item.literal ((⟨.neg,g.input,g.left⟩ : Literal Sym).subst ρ) ∈ f.clause :=
      hperm.mem_iff.mp (by simp [Flow.clause,Clause.subst,Item.subst])
    have h₂ : Item.literal ((⟨.pos,g.output,g.right⟩ : Literal Sym).subst ρ) ∈ f.clause :=
      hperm.mem_iff.mp (by simp [Flow.clause,Clause.subst,Item.subst])
    simp only [Flow.clause,List.mem_cons,List.not_mem_nil,or_false,Item.literal.injEq] at h₁ h₂
    have he₁ : (⟨.neg,g.input,g.left⟩ : Literal Sym).subst ρ = ⟨.neg,f.input,f.left⟩ := by
      rcases h₁ with h | h
      · exact h
      · cases h
    have he₂ : (⟨.pos,g.output,g.right⟩ : Literal Sym).subst ρ = ⟨.pos,f.output,f.right⟩ := by
      rcases h₂ with h | h
      · cases h
      · exact h
    have hi' : f.input = g.input := (congrArg Literal.symbol he₁).symm
    have ho' : f.output = g.output := (congrArg Literal.symbol he₂).symm
    have hl : g.left.subst ρ = f.left := congrArg Literal.arg he₁
    have hr : g.right.subst ρ = f.right := congrArg Literal.arg he₂
    have he : (packFlow g).subst ρ = packFlow f := by
      simp only [packFlow,Term.subst_pair,Term.subst_symbol,hl,hr,hi',ho']
    exact ⟨by rw [← he]; exact GroundSemantics.ground_term_subst ρ hρ _,
      packFlow g,List.mem_map.mpr ⟨g,i.property,rfl⟩,ρ,he⟩
  · rintro ⟨hg,z,hz,hinst⟩
    obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hz
    obtain ⟨hi,ho,ρ,hl,hr⟩ := flow_instance.mp hinst
    have hground : GroundSemantics.GroundTerm f.left ∧ GroundSemantics.GroundTerm f.right := by
      have h := (pack_ground _ _).mp hg
      exact ⟨h.1,((pack_ground _ _).mp h.2).1⟩
    refine ⟨⟨g,hg'⟩,?_,ρ,?_⟩
    · intro θ
      change [Item.literal ⟨.neg,f.input,f.left.subst θ⟩,
        Item.literal ⟨.pos,f.output,f.right.subst θ⟩] = _
      rw [hground.1 θ,hground.2 θ]
      rfl
    · change (g.clause.subst ρ).Perm f.clause
      simp [Flow.clause,Clause.subst,Item.subst,Literal.subst,hl,hr,hi,ho]

theorem packed_language_shape (L : List (Flow Sym)) (z : T)
    (h : Language (L.map packFlow) z) :
    ∃ f : Flow Sym, z = packFlow f := by
  obtain ⟨_,p,hp,ρ,hρ⟩ := h
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨⟨g.input,g.output,g.left.subst ρ,g.right.subst ρ⟩,hρ.symm⟩

theorem ground_equiv_labelled (L K : List (Flow Sym))
    (h : GroundSemantics.GroundEquivalent (operand L) (operand K)) :
    LabelEquivalent L K := by
  intro z
  constructor
  · intro hz
    obtain ⟨f,rfl⟩ := packed_language_shape L z hz
    exact (flow_ground_language K f).mp ((h f.clause).mp ((flow_ground_language L f).mpr hz))
  · intro hz
    obtain ⟨f,rfl⟩ := packed_language_shape K z hz
    exact (flow_ground_language L f).mp ((h f.clause).mpr ((flow_ground_language K f).mpr hz))

theorem F_minimum (D : Nat) (hD : 0 < D) (L : List (Flow Sym))
    (h : GroundSemantics.GroundEquivalent (operand (F D)) (operand L)) :
    3 ≤ flatRank L := by
  rw [← F_intrinsic D hD]
  exact intrinsic_minimal _ _ (ground_equiv_labelled _ _ h)

theorem G_minimum (D : Nat) (L : List (Flow Sym))
    (h : GroundSemantics.GroundEquivalent (operand (G D)) (operand L)) :
    1 ≤ flatRank L := by
  rw [← G_intrinsic D]
  exact intrinsic_minimal _ _ (ground_equiv_labelled _ _ h)

end Split
end ResourceScanner
end TranscendentalSyntax
