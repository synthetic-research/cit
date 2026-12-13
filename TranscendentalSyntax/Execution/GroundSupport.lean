import TranscendentalSyntax.Interactions.GroundWitness
import TranscendentalSyntax.Execution.Execution

/-!
# Grounding commutes with closed execution (support only)

Ground execution uses the original accepted interaction carrier over
ground-decorated source indices. A successful ground matching has
literal-argument equality, since substitutions cannot change ground
terms. We forget multiplicities and quotient representative choices.
-/
namespace TranscendentalSyntax
namespace GroundSemantics

open FiniteUnification

universe u v
variable {ι : Type u} {Symbol : Type v}
variable (P : ι → Clause Symbol) (c : Symbol) (A : Symbol → Prop)

private theorem filterMap_agree {α β : Type _} {l : List α} {f g : α → Option β}
    (h : ∀ a ∈ l, f a = g a) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons,List.filterMap_cons,h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem decorate_solves (δ : Interaction ι) (ρ : Nat → Term Symbol)
    (hg : GroundSub ρ) (hs : Solves (δ.equations P) ρ) :
    Solves ((erase (decorate δ ρ hg)).equations P) (merged c (decorate δ ρ hg)) := by
  rw [erase_decorate]
  intro q hq
  obtain ⟨l,hl,ha,hb⟩ := Interaction.mem_equations.mp hq
  obtain ⟨a,ha',hea⟩ := Interaction.argument_eq_some.mp ha
  obtain ⟨b,hb',heb⟩ := Interaction.argument_eq_some.mp hb
  have h₁ := Interaction.inst_lt_of_literal_eq_some ha'
  have h₂ := Interaction.inst_lt_of_literal_eq_some hb'
  have he := hs q hq
  change q.1.subst ρ = q.2.subst ρ at he
  change q.1.subst (merged c (decorate δ ρ hg)) =
    q.2.subst (merged c (decorate δ ρ hg))
  rw [← hea,← heb,Term.subst_rename,Term.subst_rename] at he ⊢
  simp only [merged_slot,local_decorate c δ ρ hg _ h₁,
    local_decorate c δ ρ hg _ h₂]
  exact he

include c in
theorem decorate_resolvent (δ : Interaction ι) (ρ : Nat → Term Symbol)
    (hg : GroundSub ρ) (μ : Nat → Term Symbol) :
    (decorate δ ρ hg).resolventWith (programme P) μ = δ.resolventWith P ρ := by
  rw [resolvent_ground P c,erase_decorate]
  unfold Interaction.resolventWith
  apply filterMap_agree
  intro o ho
  have hn := Interaction.inst_lt_of_mem_unlinked ho
  cases h : δ.item P o with
  | none => rfl
  | some x =>
    simp only [Option.map_some]
    congr 1
    rw [Item.rename,Item.subst_comp,Item.subst_comp]
    simp only [Term.subst_var,merged_slot,local_decorate c δ ρ hg _ hn]

/-- The ground instances of symbolic accepted resolvents, forgetting
class multiplicity and list order. -/
def SymbolicSupport [DecidableEq Symbol] (D : Clause Symbol) : Prop :=
  ∃ δ : Interaction ι, δ.Accepted P A .closed ∧ GroundInstance (δ.resolvent P) D

/-- Ground execution support, using exactly the same acceptance and
resolvent machinery on ground source instances. -/
def GroundSupport [DecidableEq Symbol] (D : Clause Symbol) : Prop :=
  ∃ δ : Interaction (GroundIndex ι Symbol),
    δ.Accepted (programme P) A .closed ∧ (δ.resolvent (programme P)).Perm D

include c in
theorem support_commutes [DecidableEq Symbol] (D : Clause Symbol) :
    SymbolicSupport P A D ↔ GroundSupport P A D := by
  constructor
  · rintro ⟨δ,ha,hD⟩
    obtain ⟨μ,hμ⟩ := Interaction.solvable_iff_unifier.mp ha.solvable
    have hm := Interaction.unifier_principal hμ
    obtain ⟨θ,hθ,hperm⟩ := (ground_instance_iff c _ _).mp hD
    let ρ := fun z => (μ z).subst θ
    have hg : GroundSub ρ := fun z => ground_term_subst θ hθ (μ z)
    have hs : Solves (δ.equations P) ρ := by
      intro q hq
      have he := hm.1 q hq
      change q.1.subst μ = q.2.subst μ at he
      change q.1.subst ρ = q.2.subst ρ
      rw [show q.1.subst ρ = (q.1.subst μ).subst θ from (Term.subst_comp μ θ _).symm,
        show q.2.subst ρ = (q.2.subst μ).subst θ from (Term.subst_comp μ θ _).symm,he]
    let γ := decorate δ ρ hg
    have hacc : γ.Accepted (programme P) A .closed := by
      apply (accepted_closed_iff P c γ).mpr
      refine ⟨?_,decorate_solves P c δ ρ hg hs,?_⟩
      · simpa [γ] using ha.admissible
      · simpa [γ] using ha.complete
    refine ⟨γ,hacc,?_⟩
    rw [Interaction.resolvent,show γ.resolventWith (programme P) ((γ.unifier (programme P)).getD Term.var) =
      δ.resolventWith P ρ from decorate_resolvent P c δ ρ hg _]
    rw [Interaction.resolvent,hμ,Option.getD_some,Interaction.resolventWith_subst] at hperm
    exact hperm
  · rintro ⟨γ,ha,hperm⟩
    obtain ⟨had,hs,hcl⟩ := (accepted_closed_iff P c γ).mp ha
    let δ := erase γ
    have hacc : δ.Accepted P A .closed := ⟨had,⟨merged c γ,hs⟩,hcl⟩
    obtain ⟨μ,hμ⟩ := Interaction.solvable_iff_unifier.mp hacc.solvable
    obtain ⟨θ,hθ⟩ := Interaction.resolventWith_instanceOf (Interaction.unifier_principal hμ) hs
    have he : γ.resolvent (programme P) = δ.resolventWith P (merged c γ) :=
      resolvent_ground P c γ _
    rw [he] at hperm
    have hD : GroundClause D := by
      intro τ
      have hf : ∀ x ∈ δ.resolventWith P (merged c γ), x.subst τ = x := by
        -- Each item of a ground resolvent is a ground substituted item.
        intro x hx
        unfold Interaction.resolventWith at hx
        obtain ⟨o,_,ho⟩ := List.mem_filterMap.mp hx
        cases hi : δ.item P o with
        | none => simp [hi] at ho
        | some w =>
          have hx' : (w.rename (slot o.inst)).subst (merged c γ) = x := Option.some.inj (by simpa only [hi,Option.map_some] using ho)
          rw [← hx']
          exact ground_item_subst _ (merged_ground c γ) _ τ
      have hf' : ∀ x ∈ D, x.subst τ = x := fun x hx => hf x (hperm.mem_iff.mpr hx)
      have hmap : ∀ (L : Clause Symbol), (∀ x ∈ L, x.subst τ = x) → L.map (Item.subst τ) = L := by
        intro L hL
        induction L with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.map_cons]
          rw [hL x (by simp),ih (fun z hz => hL z (List.mem_cons.mpr (Or.inr hz)))]
      exact hmap D hf'
    refine ⟨δ,hacc,hD,θ,?_⟩
    rw [Interaction.resolvent,hμ,Option.getD_some]
    exact hθ.trans hperm

end GroundSemantics
end TranscendentalSyntax
