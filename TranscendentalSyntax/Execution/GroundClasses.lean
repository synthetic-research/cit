import TranscendentalSyntax.Execution.GroundSupport
import TranscendentalSyntax.Execution.Execution

/-!
# Ground support on execution classes

Ground observation ignores the choice of representative and
multiplicity, not the item multiplicity inside a clause.
-/
namespace TranscendentalSyntax
namespace GroundSemantics

universe u v
variable {ι : Type u} {Symbol : Type v}

theorem ground_instance_variant {C C' D : Clause Symbol} (h : Clause.Variant C C') :
    GroundInstance C D ↔ GroundInstance C' D :=
  ⟨fun hD => ⟨hD.1,h.2.trans hD.2⟩,fun hD => ⟨hD.1,h.1.trans hD.2⟩⟩

theorem ground_perm_of_instance {C D : Clause Symbol}
    (hg : GroundClause C) (h : Clause.InstanceOf C D) : C.Perm D := by
  obtain ⟨ρ,hρ⟩ := h
  rw [hg] at hρ
  exact hρ

theorem ground_resolvent [DecidableEq Symbol] (P : ι → Clause Symbol) (c : Symbol)
    (δ : Interaction (GroundIndex ι Symbol)) :
    GroundClause (δ.resolvent (programme P)) := by
  intro θ
  unfold Interaction.resolvent
  rw [resolvent_ground P c δ,Interaction.resolventWith_subst]
  have he : (fun z => (merged c δ z).subst θ) = merged c δ :=
    funext fun z => merged_ground c δ z θ
  rw [he]

def ClassGroundSupport [DecidableEq Symbol] (P : ι → Clause Symbol)
    (A : Symbol → Prop) (D : Clause Symbol) : Prop :=
  ∃ κ : Execution P A .closed, GroundInstance (Execution.resolvent P A .closed κ) D

def GroundClassSupport [DecidableEq Symbol] (P : ι → Clause Symbol)
    (A : Symbol → Prop) (D : Clause Symbol) : Prop :=
  ∃ κ : Execution (programme P) A .closed,
    (Execution.resolvent (programme P) A .closed κ).Perm D

theorem symbolic_class_iff [DecidableEq Symbol] (P : ι → Clause Symbol)
    (A : Symbol → Prop) (D : Clause Symbol) :
    SymbolicSupport P A D ↔ ClassGroundSupport P A D := by
  constructor
  · rintro ⟨δ,ha,hD⟩
    obtain ⟨e⟩ := Execution.isomorphic_rep P A .closed δ ha
    exact ⟨Execution.mk P A .closed δ ha,
      (ground_instance_variant (e.resolvent_variant P)).mp hD⟩
  · rintro ⟨κ,hD⟩
    exact ⟨Execution.rep P A .closed κ,Execution.rep_accepted P A .closed κ,hD⟩

theorem ground_class_iff [DecidableEq Symbol] (P : ι → Clause Symbol) (c : Symbol)
    (A : Symbol → Prop) (D : Clause Symbol) :
    GroundSupport P A D ↔ GroundClassSupport P A D := by
  constructor
  · rintro ⟨δ,ha,hD⟩
    let Q := programme P
    let κ := Execution.mk Q A .closed δ ha
    obtain ⟨e⟩ := Execution.isomorphic_rep Q A .closed δ ha
    have hv := e.resolvent_variant Q
    have hp := ground_perm_of_instance
      (ground_resolvent P c (Execution.rep Q A .closed κ)) hv.2
    exact ⟨κ,hp.trans hD⟩
  · rintro ⟨κ,hD⟩
    exact ⟨Execution.rep (programme P) A .closed κ,
      Execution.rep_accepted (programme P) A .closed κ,hD⟩

/-- The grounding-execution commutation law on the existing execution
quotient, interpreted as support modulo clause permutation. -/
theorem class_support_commutes [DecidableEq Symbol] (P : ι → Clause Symbol) (c : Symbol)
    (A : Symbol → Prop) (D : Clause Symbol) :
    ClassGroundSupport P A D ↔ GroundClassSupport P A D :=
  (symbolic_class_iff P A D).symm.trans
    ((support_commutes P c A D).trans (ground_class_iff P c A D))

end GroundSemantics
end TranscendentalSyntax
