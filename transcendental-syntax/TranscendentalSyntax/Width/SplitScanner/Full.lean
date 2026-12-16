import TranscendentalSyntax.Width.SplitScanner.Scalar

/-!
# Full ground equivalence of the split composition and its template

Every accepted interaction is open. Thus all ground results are
public pairs, up to permutation, not just those selected by the
pair observation. So the composite of Proposition 3.5 (Paper IV at
e2082f50, RES-015) has no clause `[ ]`, as Proposition 4.6 (RES-024)
uses.
-/
namespace TranscendentalSyntax
namespace ResourceScanner
namespace Split

open ResourceInteraction GroundSemantics FiniteUnification

theorem combined_full_ground (D : Nat) :
    GroundEquivalent (Execution.resolvent (operand (combined D)) selected .closed)
      (fun _ : Unit => (outputFlow D).clause) := by
  intro C
  constructor
  · rintro ⟨κ,hC⟩
    let δ := Execution.rep (operand (combined D)) selected .closed κ
    have ha := Execution.rep_accepted (operand (combined D)) selected .closed κ
    obtain ⟨d,x,ho⟩ := order_exists ha.admissible
    have hc := no_closed_cycle ho ha
    obtain ⟨μ,hμ⟩ := Interaction.solvable_iff_unifier.mp ha.solvable
    change δ.unifier (ResourceInteraction.programme Subtype.val) = some μ at hμ
    have hp := split_resolventWith_pair ho ha hc μ
    change GroundInstance (δ.resolvent (ResourceInteraction.programme Subtype.val)) C at hC
    rw [Interaction.resolvent,hμ,Option.getD_some] at hC
    have hC' := (ground_instance_variant (Clause.Variant.of_perm hp)).mp hC
    obtain ⟨θ,hθ,hperm⟩ := (ground_instance_iff .stop _ _).mp hC'
    let s := ((leftArg Subtype.val δ (x 0)).subst μ).subst θ
    let t := ((rightArg Subtype.val δ (x d)).subst μ).subst θ
    have hperm' : (GroundProbe.flowClause .a .b s t).Perm C := hperm
    have hpair : ClassGroundSupport (operand (combined D)) selected
        (GroundProbe.flowClause .a .b s t) := by
      refine ⟨κ,?_⟩
      change GroundInstance (δ.resolvent (ResourceInteraction.programme Subtype.val)) _
      rw [Interaction.resolvent,hμ,Option.getD_some]
      apply (ground_instance_variant (Clause.Variant.of_perm hp)).mpr
      exact (ground_instance_iff .stop _ _).mpr ⟨θ,hθ,List.Perm.refl _⟩
    obtain ⟨ρ,hρ,hs,ht⟩ := (execution_template_exact D s t).mp hpair
    have hg : GroundSub ρ := fun z => (ground_iff_holes _).mpr (hρ z)
    refine ⟨(),(ground_instance_iff .stop _ _).mpr ⟨ρ,hg,?_⟩⟩
    change ((outputFlow D).clause.subst ρ).Perm C
    change (template D .enter).subst ρ = s at hs
    change (template D .done).subst ρ = t at ht
    simpa only [GroundProbe.flowClause,outputFlow,Flow.clause,Clause.subst,List.map_cons,List.map_nil,Item.subst,Literal.subst,hs,ht] using hperm'
  · rintro ⟨_,hC⟩
    obtain ⟨ρ,hρ,hperm⟩ := (ground_instance_iff .stop _ _).mp hC
    let s := (template D .enter).subst ρ
    let t := (template D .done).subst ρ
    have hp : TemplatePairs D s t :=
      ⟨ρ,fun z => (ground_iff_holes _).mp (hρ z),rfl,rfl⟩
    obtain ⟨κ,hκ⟩ := (execution_template_exact D s t).mpr hp
    refine ⟨κ, ?_⟩
    -- Groundness of the observed C follows directly from the source instance.
    exact ⟨hC.1,hκ.2.trans (Clause.InstanceOf.of_perm hperm)⟩

theorem composition_full_ground (D : Nat) :
    GroundEquivalent
      (Execution.resolvent (add (operand (F D)) (operand (G D))) selected .closed)
      (fun _ : Unit => (outputFlow D).clause) :=
  (execution_ground_congruence _ _ .stop (combined_add_equivalent D) selected).symm.trans
    (combined_full_ground D)

end Split
end ResourceScanner
end TranscendentalSyntax
