import TranscendentalSyntax.Execution.ResourceScannerAccepted
import TranscendentalSyntax.Interactions.Variants
import TranscendentalSyntax.Interactions.Invariance
import TranscendentalSyntax.Execution.Execution

/-!
# Exponential residuals of execution classes

The quotient chooses an arbitrary representative. Use the existing
isomorphism/variant theorem and the sign-distinguished endpoint
pair to transfer exact counts and linearity to that representative.
-/
namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceOverlay ResourceClosure ResourceInteraction

theorem variant_pair {a b : Literal Sym} {C : Clause Sym}
    (ha : a.sign = .neg) (hb : b.sign = .pos)
    (h : Clause.Variant [.literal a,.literal b] C) :
    ∃ ρ σ : Nat → T, C.Perm [.literal (a.subst ρ),.literal (b.subst ρ)] ∧
      (a.arg.subst ρ).subst σ = a.arg ∧ (b.arg.subst ρ).subst σ = b.arg := by
  obtain ⟨⟨ρ,hρ⟩,⟨σ,hσ⟩⟩ := h
  have hp : [.literal (a.subst ρ),.literal (b.subst ρ)].Perm C := hρ
  have hback : [Item.literal ((a.subst ρ).subst σ),Item.literal ((b.subst ρ).subst σ)].Perm
      [.literal a,.literal b] := (hp.map (Item.subst σ)).trans hσ
  have hma : Item.literal ((a.subst ρ).subst σ) ∈ [Item.literal a,Item.literal b] :=
    hback.mem_iff.mp (by simp)
  have hmb : Item.literal ((b.subst ρ).subst σ) ∈ [Item.literal a,Item.literal b] :=
    hback.mem_iff.mp (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Item.literal.injEq] at hma hmb
  have hea : (a.subst ρ).subst σ = a := by
    rcases hma with h | h
    · exact h
    · have hs := congrArg Literal.sign h
      simp only [Literal.subst_sign,ha,hb] at hs
      cases hs
  have heb : (b.subst ρ).subst σ = b := by
    rcases hmb with h | h
    · have hs := congrArg Literal.sign h
      simp only [Literal.subst_sign,ha,hb] at hs
      cases hs
    · exact h
  exact ⟨ρ,σ,hp.symm,congrArg Literal.arg hea,congrArg Literal.arg heb⟩

/-- The execution class, not only a convenient representative, has an
exponential principal residual. -/
theorem public_execution (D : Nat) :
    ∃ κ : Execution (programme (Subtype.val : Source D → Flow Sym)) selected .closed,
      ∃ a b : Literal Sym, a.sign = .neg ∧ b.sign = .pos ∧
        holes a.arg = 2^D ∧ holes b.arg = 2^D ∧ Linear a.arg ∧ Linear b.arg ∧
        (Execution.resolvent (programme Subtype.val) selected .closed κ).Perm [.literal a,.literal b] := by
  let κ := Execution.mk (programme (Subtype.val : Source D → Flow Sym)) selected .closed
    (publicInteraction D) (public_accepted D)
  obtain ⟨a,b,ha,hb,hca,hcb,hla,hlb,hperm⟩ := public_resolvent D
  obtain ⟨e⟩ := Execution.isomorphic_rep (programme (Subtype.val : Source D → Flow Sym))
    selected .closed (publicInteraction D) (public_accepted D)
  have hv : Clause.Variant [.literal a,.literal b]
      (Execution.resolvent (programme Subtype.val) selected .closed κ) :=
    (Clause.Variant.of_perm hperm.symm).trans (e.resolvent_variant (programme Subtype.val))
  obtain ⟨ρ,σ,hp,hfa,hfb⟩ := variant_pair ha hb hv
  exact ⟨κ,a.subst ρ,b.subst ρ,ha,hb,
    (holes_eq_of_instances ρ σ rfl hfa).symm.trans hca,
    (holes_eq_of_instances ρ σ rfl hfb).symm.trans hcb,
    linear_of_mutual ρ σ rfl hfa hla,linear_of_mutual ρ σ rfl hfb hlb,hp⟩

/-- The cap-three side of the structural boundary, packaged in one
statement: finite linear balanced source, explicit polynomial bounds,
and an actual execution class with exponential residual arguments. -/
theorem cap_three_exponential (D : Nat) :
    (source D).length = 4*D+3 ∧
    (∀ f ∈ source D, cappedRule 3 f.left f.right ∧
      nodes f.left ≤ sourceBound D ∧ nodes f.right ≤ sourceBound D) ∧
    (∃ κ : Execution (programme (Subtype.val : Source D → Flow Sym)) selected .closed,
      ∃ a b : Literal Sym, a.sign = .neg ∧ b.sign = .pos ∧
        holes a.arg = 2^D ∧ holes b.arg = 2^D ∧ Linear a.arg ∧ Linear b.arg ∧
        (Execution.resolvent (programme Subtype.val) selected .closed κ).Perm [.literal a,.literal b]) :=
  ⟨source_length D,fun f hf => ⟨source_capped D f hf,source_size D f hf⟩,public_execution D⟩

end ResourceScanner
end TranscendentalSyntax
