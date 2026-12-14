import TranscendentalSyntax.Execution.ResourceSplitRank
import TranscendentalSyntax.Execution.GroundClasses

/-!
# Public pair observations of actual split execution classes

The joint-solution characterization transfers through principal
factorization to the existing execution quotient. Scalar support is
kept separate; this theorem neither requires nor asserts its absence.
-/
namespace TranscendentalSyntax
namespace ResourceScanner
namespace Split

open ResourceInteraction ResourceOverlay ResourceRepresentation FiniteUnification

theorem ground_iff_holes (t : T) : GroundSemantics.GroundTerm t ↔ holes t = 0 := by
  constructor
  · intro h
    have he := h (fun _ => .symbol .stop)
    rw [← he]
    exact ground_all t
  · intro h ρ
    exact holes_zero_subst t ρ h

theorem split_open_ports {D d : Nat} {δ : Interaction (SplitSource D)} {x : Nat → Nat}
    (ho : Order δ d x) (ha : δ.Accepted (programme Subtype.val) selected .closed)
    (hc : ¬ Edge δ (x d) (x 0)) :
    (δ.instances[x 0]'(ho.1.1 0 (Nat.zero_le _))).val.input = .a ∧
      (δ.instances[x d]'(ho.1.1 d (Nat.le_refl _))).val.output = .b := by
  have h₀ := ho.1.1 0 (Nat.zero_le _)
  have hd := ho.1.1 d (Nat.le_refl _)
  have hneg := (path_unlinked ho ha.admissible hc (neg (x 0))).mpr (Or.inl rfl)
  have hpos := (path_unlinked ho ha.admissible hc (pos (x d))).mpr (Or.inr rfl)
  have hn := unlinked_unselected ha hneg
    (Interaction.literal_eq_some.mpr (neg_item (F := Subtype.val) (List.getElem?_eq_getElem h₀)))
  have hp := unlinked_unselected ha hpos
    (Interaction.literal_eq_some.mpr (pos_item (F := Subtype.val) (List.getElem?_eq_getElem hd)))
  exact ⟨(combined_ports D _ (δ.instances[x 0]'h₀).property).1.resolve_right hn,
    (combined_ports D _ (δ.instances[x d]'hd).property).2.resolve_right hp⟩

theorem split_resolventWith_pair {D d : Nat} {δ : Interaction (SplitSource D)} {x : Nat → Nat}
    (ho : Order δ d x) (ha : δ.Accepted (programme Subtype.val) selected .closed)
    (hc : ¬ Edge δ (x d) (x 0)) (ρ : Nat → T) :
    (δ.resolventWith (programme Subtype.val) ρ).Perm
      (GroundProbe.flowClause .a .b ((leftArg Subtype.val δ (x 0)).subst ρ)
        ((rightArg Subtype.val δ (x d)).subst ρ)) := by
  have hp := open_resolventWith_ports ho ha.admissible hc ρ
  obtain ⟨hin,hout⟩ := split_open_ports ho ha hc
  change (δ.resolventWith (programme Subtype.val) ρ).Perm
    [.literal ⟨.neg,(δ.instances[x 0]'(ho.1.1 0 (Nat.zero_le _))).val.input,
      (leftArg Subtype.val δ (x 0)).subst ρ⟩,
     .literal ⟨.pos,(δ.instances[x d]'(ho.1.1 d (Nat.le_refl _))).val.output,
      (rightArg Subtype.val δ (x d)).subst ρ⟩] at hp
  rw [hin,hout] at hp
  exact hp

theorem pair_perm_args {s t u v : T}
    (h : (GroundProbe.flowClause .a .b s t).Perm (GroundProbe.flowClause .a .b u v)) :
    s = u ∧ t = v := by
  have h₁ : Item.literal (⟨.neg,.a,s⟩ : Literal Sym) ∈ GroundProbe.flowClause .a .b u v :=
    h.mem_iff.mp (by simp [GroundProbe.flowClause])
  have h₂ : Item.literal (⟨.pos,.b,t⟩ : Literal Sym) ∈ GroundProbe.flowClause .a .b u v :=
    h.mem_iff.mp (by simp [GroundProbe.flowClause])
  simp only [GroundProbe.flowClause,List.mem_cons,List.not_mem_nil,or_false,Item.literal.injEq] at h₁ h₂
  refine ⟨?_,?_⟩
  · rcases h₁ with he | he
    · exact congrArg Literal.arg he
    · cases he
  · rcases h₂ with he | he
    · cases he
    · exact congrArg Literal.arg he

/-- Exact public ground-pair support of the actual execution quotient. -/
theorem execution_pair_exact (D : Nat) (s t : T) :
    GroundSemantics.ClassGroundSupport (programme (Subtype.val : SplitSource D → Flow Sym))
      selected (GroundProbe.flowClause .a .b s t) ↔ SplitGroundPairs D s t := by
  rw [← GroundSemantics.symbolic_class_iff]
  constructor
  · rintro ⟨δ,ha,hD⟩
    obtain ⟨μ,hμ⟩ := Interaction.solvable_iff_unifier.mp ha.solvable
    have hm := Interaction.unifier_principal hμ
    obtain ⟨θ,hθ,hperm⟩ := (GroundSemantics.ground_instance_iff .stop _ _).mp hD
    let ρ := fun z => (μ z).subst θ
    have hs : Solves (δ.equations (programme Subtype.val)) ρ := by
      intro eq he
      have he' := hm.1 eq he
      change eq.1.subst μ = eq.2.subst μ at he'
      change eq.1.subst ρ = eq.2.subst ρ
      rw [show eq.1.subst ρ = (eq.1.subst μ).subst θ from (Term.subst_comp μ θ _).symm,
        show eq.2.subst ρ = (eq.2.subst μ).subst θ from (Term.subst_comp μ θ _).symm,he']
    rw [Interaction.resolvent,hμ,Option.getD_some,Interaction.resolventWith_subst] at hperm
    change (δ.resolventWith (programme Subtype.val) ρ).Perm _ at hperm
    obtain ⟨d,x,ho⟩ := order_exists ha.admissible
    have hc : ¬ Edge δ (x d) (x 0) := by
      intro he
      have hz := cycle_resolventWith ho ha.admissible he ρ
      rw [hz] at hperm
      have hlen := hperm.length_eq
      cases hlen
    have hp := split_resolventWith_pair ho ha hc ρ
    obtain ⟨he₁,he₂⟩ := pair_perm_args (hp.symm.trans hperm)
    refine ⟨δ,d,x,ρ,ho,ha,hc,hs,he₁,he₂,?_,?_⟩
    · rw [← he₁,← ground_iff_holes]
      exact GroundSemantics.ground_term_subst ρ (fun z => GroundSemantics.ground_term_subst θ hθ (μ z)) _
    · rw [← he₂,← ground_iff_holes]
      exact GroundSemantics.ground_term_subst ρ (fun z => GroundSemantics.ground_term_subst θ hθ (μ z)) _
  · rintro ⟨δ,d,x,ρ,ho,ha,hc,hs,he₁,he₂,hg,hg'⟩
    obtain ⟨μ,hμ⟩ := Interaction.solvable_iff_unifier.mp ha.solvable
    obtain ⟨θ,hθ⟩ := Interaction.resolventWith_instanceOf (Interaction.unifier_principal hμ) hs
    have hp := split_resolventWith_pair ho ha hc ρ
    rw [he₁,he₂] at hp
    refine ⟨δ,ha,?_,θ,?_⟩
    · intro τ
      change [Item.literal ⟨.neg,.a,s.subst τ⟩,Item.literal ⟨.pos,.b,t.subst τ⟩] = _
      rw [(ground_iff_holes s).mpr hg τ,(ground_iff_holes t).mpr hg' τ]
      rfl
    · rw [Interaction.resolvent,hμ,Option.getD_some]
      exact hθ.trans hp

theorem execution_template_exact (D : Nat) (s t : T) :
    GroundSemantics.ClassGroundSupport (programme (Subtype.val : SplitSource D → Flow Sym))
      selected (GroundProbe.flowClause .a .b s t) ↔ TemplatePairs D s t :=
  (execution_pair_exact D s t).trans (split_ground_exact D s t)

end Split
end ResourceScanner
end TranscendentalSyntax
