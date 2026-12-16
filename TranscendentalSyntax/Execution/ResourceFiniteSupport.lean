import TranscendentalSyntax.Execution.ResourceFiniteShape
import TranscendentalSyntax.Execution.GroundCongruence

/-!
# Finite support modulo variants at cap two

Pack both arguments and their port labels into a single term.
Enumerate bounded patterns, decode to clauses, and retain only
candidates that have an actual execution representative. Choosing
those representatives preserves the verified cap and balance.
-/
namespace TranscendentalSyntax
namespace ResourceInteraction

open ResourceAlphabet GroundBasis ResourceOverlay GroundSemantics
universe u v
variable {ι : Type u} {Symbol : Type v}
variable {F : ι → Flow Symbol} {A : Symbol → Prop}

def packClause (a b : Symbol) (s t : Term Symbol) : Term Symbol :=
  .pair s (.pair t (.pair (.symbol a) (.symbol b)))

def unpackClause : Term Symbol → Clause Symbol
  | .pair s (.pair t (.pair (.symbol a) (.symbol b))) =>
      [.literal ⟨.neg,a,s⟩,.literal ⟨.pos,b,t⟩]
  | _ => []

def candidates (S : List Symbol) (B : Nat) : List (Clause Symbol) :=
  [] :: (enumerate S (2*B+5) (2*B+5)).map unpackClause

theorem finite_shape_cover (S : List Symbol) (B : Nat) (C : Clause Symbol)
    (h : FiniteShape S B C) :
    ∃ D ∈ candidates S B, Clause.Variant C D := by
  rcases h with rfl | ⟨a,b,ha,hb,has,hbs,hla,hlb,hna,hnb,hp⟩
  · exact ⟨[],by simp [candidates],Clause.Variant.refl _⟩
  · cases a with
    | mk sa pa s =>
      cases b with
      | mk sb pb t =>
        dsimp at ha hb has hbs hla hlb hna hnb
        subst sa
        subst sb
        let z := packClause pa pb s t
        have hz : Over S z := by
          intro c hc
          simp only [z,packClause,symbols,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
          rcases hc with hc | hc | hc | hc
          · exact hla c hc
          · exact hlb c hc
          · rwa [hc]
          · rwa [hc]
        have hsize : nodes z ≤ 2*B+5 := by
          change 1+nodes s+(1+nodes t+(1+1+1)) ≤ 2*B+5
          omega
        obtain ⟨w,hw,⟨ρ,hρ⟩,⟨σ,hσ⟩⟩ := finite_variants S (2*B+5) z hz hsize
        refine ⟨unpackClause w,List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨w,hw,rfl⟩)),?_⟩
        have he : w = packClause pa pb (s.subst σ) (t.subst σ) := hσ.symm
        rw [he] at hρ ⊢
        have hst : (s.subst σ).subst ρ = s ∧ (t.subst σ).subst ρ = t :=
          ⟨(Term.pair.inj hρ).1,(Term.pair.inj (Term.pair.inj hρ).2).1⟩
        apply (Clause.Variant.of_perm hp).trans
        constructor
        · exact ⟨σ,by simp [packClause,unpackClause,Clause.subst,Item.subst,Literal.subst]⟩
        · exact ⟨ρ,by simp [packClause,unpackClause,Clause.subst,Item.subst,Literal.subst,hst.1,hst.2]⟩

/-- Choose at most one actual representative per candidate, ignoring
candidates not realized by any index. This is a finite existence
construction, not a decision procedure for realization. -/
noncomputable def representatives {κ : Type u} (P : κ → Clause Symbol)
    (L : List (Clause Symbol)) : List (Clause Symbol) := by
  classical
  exact L.filterMap fun D =>
    if h : ∃ i, Clause.Variant (P i) D then some (P (Classical.choose h)) else none

theorem representative_actual {κ : Type u} (P : κ → Clause Symbol)
    (L : List (Clause Symbol)) (C : Clause Symbol) (h : C ∈ representatives P L) :
    ∃ i, P i = C := by
  classical
  obtain ⟨D,_,hD⟩ := List.mem_filterMap.mp h
  split at hD
  · exact ⟨_,Option.some.inj hD⟩
  · cases hD

theorem representative_cover {κ : Type u} (P : κ → Clause Symbol)
    (L : List (Clause Symbol)) (h : ∀ i, ∃ D ∈ L, Clause.Variant (P i) D)
    (i : κ) : ∃ C ∈ representatives P L, Clause.Variant (P i) C := by
  classical
  obtain ⟨D,hD,hv⟩ := h i
  have he : ∃ j, Clause.Variant (P j) D := ⟨i,hv⟩
  refine ⟨P (Classical.choose he),List.mem_filterMap.mpr ⟨D,hD,?_⟩,
    hv.trans (Classical.choose_spec he).symm⟩
  rw [dite_eq_left he]

def listFamily (L : List (Clause Symbol)) : {C : Clause Symbol // C ∈ L} → Clause Symbol := Subtype.val

theorem representative_equiv {κ : Type u} (P : κ → Clause Symbol)
    (L : List (Clause Symbol)) (h : ∀ i, ∃ D ∈ L, Clause.Variant (P i) D) :
    GroundEquivalent P (listFamily (representatives P L)) := by
  intro D
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨C,hC,hv⟩ := representative_cover P L h i
    exact ⟨⟨C,hC⟩,(ground_instance_variant hv).mp hi⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := representative_actual P L i.val i.property
    exact ⟨j,hj ▸ hi⟩

theorem finite_capped_support [DecidableEq Symbol] (S : List Symbol) (c : Symbol)
    (hc : c ∈ S) (hF : SourceOver F S) (M H k : Nat) (hk : k ≤ 2)
    (hsize : ∀ i, ResourcePath.Path.capTwoRule M (F i).left (F i).right ∧
      ResourcePath.balancedRule H (F i).left (F i).right)
    (hcap : ∀ i, ResourceClosure.cappedRule k (F i).left (F i).right) :
    ∃ L : List (Clause Symbol),
      (∀ C ∈ L, CappedClause k C) ∧
      (∀ C ∈ L, ∃ i : Execution (programme F) A .closed,
        Execution.resolvent (programme F) A .closed i = C) ∧
      GroundEquivalent (Execution.resolvent (programme F) A .closed) (listFamily L) := by
  let P := Execution.resolvent (programme F) A .closed
  let K := candidates S ((1+2*M)*((H+1)*(H+1))+M)
  have hcover : ∀ i, ∃ D ∈ K, Clause.Variant (P i) D := by
    intro i
    exact finite_shape_cover S _ _ (accepted_finite_shape S c hc hF M H hsize
      (Execution.rep_accepted (programme F) A .closed i))
  refine ⟨representatives P K,?_,representative_actual P K,representative_equiv P K hcover⟩
  intro C hC
  obtain ⟨i,hi⟩ := representative_actual P K C hC
  rw [← hi]
  exact execution_capped hk hcap i

end ResourceInteraction
end TranscendentalSyntax
