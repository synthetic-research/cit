import TranscendentalSyntax.Execution.GroundCongruence

/-!
# Relabeling and staged ground contexts

Paper III relabels only the symbol at the head of a literal, not
the symbols in its argument or in plain terms. At the level of
ground equivalence, preservation holds even for noninjective maps.
Equivariance of execution under relabeling is a separate statement
and requires bijections (or suitable injectivity hypotheses).
-/
namespace TranscendentalSyntax
namespace GroundSemantics

universe u u' v
variable {ι : Type u} {ι' : Type u'} {Symbol : Type v}

def relabelItem (f : Symbol → Symbol) : Item Symbol → Item Symbol
  | .term t => .term t
  | .literal a => .literal { a with symbol := f a.symbol }

def relabelClause (f : Symbol → Symbol) (C : Clause Symbol) : Clause Symbol :=
  C.map (relabelItem f)

def relabel (f : Symbol → Symbol) (P : ι → Clause Symbol) : ι → Clause Symbol :=
  fun i => relabelClause f (P i)

theorem relabelItem_subst (f : Symbol → Symbol) (ρ : Nat → Term Symbol) (x : Item Symbol) :
    (relabelItem f x).subst ρ = relabelItem f (x.subst ρ) := by
  cases x <;> rfl

theorem relabelClause_subst (f : Symbol → Symbol) (ρ : Nat → Term Symbol) (C : Clause Symbol) :
    (relabelClause f C).subst ρ = relabelClause f (C.subst ρ) := by
  unfold relabelClause Clause.subst
  rw [List.map_map,List.map_map]
  congr 1
  funext x
  exact relabelItem_subst f ρ x

/-- Relabeling pushes forward ground support, modulo clause permutation. -/
theorem source_relabel_iff (P : ι → Clause Symbol) (c : Symbol)
    (f : Symbol → Symbol) (D : Clause Symbol) :
    SourceGroundSupport (relabel f P) D ↔
      ∃ C, SourceGroundSupport P C ∧ (relabelClause f C).Perm D := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨ρ,hρ,hp⟩ := (ground_instance_iff c _ _).mp hi
    refine ⟨(P i).subst ρ,⟨i,(ground_instance_iff c _ _).mpr
      ⟨ρ,hρ,List.Perm.refl _⟩⟩,?_⟩
    change ((relabelClause f (P i)).subst ρ).Perm D at hp
    rwa [relabelClause_subst] at hp
  · rintro ⟨C,⟨i,hi⟩,hp⟩
    obtain ⟨ρ,hρ,hp'⟩ := (ground_instance_iff c _ _).mp hi
    refine ⟨i,(ground_instance_iff c _ _).mpr ⟨ρ,hρ,?_⟩⟩
    change ((relabelClause f (P i)).subst ρ).Perm D
    rw [relabelClause_subst]
    exact (hp'.map (relabelItem f)).trans hp

theorem GroundIncludes.relabel {P : ι → Clause Symbol} {Q : ι' → Clause Symbol}
    (h : GroundIncludes P Q) (c : Symbol) (f : Symbol → Symbol) :
    GroundIncludes (relabel f P) (relabel f Q) := by
  intro D hD
  obtain ⟨C,hC,hp⟩ := (source_relabel_iff P c f D).mp hD
  exact (source_relabel_iff Q c f D).mpr ⟨C,h C hC,hp⟩

theorem GroundEquivalent.relabel {P : ι → Clause Symbol} {Q : ι' → Clause Symbol}
    (h : GroundEquivalent P Q) (c : Symbol) (f : Symbol → Symbol) :
    GroundEquivalent (relabel f P) (relabel f Q) :=
  fun D => ⟨GroundIncludes.relabel (fun C => (h C).mp) c f D,
    GroundIncludes.relabel (fun C => (h C).mpr) c f D⟩

/-- A second arbitrary interaction stage, with new context and selected
symbols, illustrates that the result concerns the output programme
itself, not just one isolated observation. -/
theorem staged_ground_congruence [DecidableEq Symbol]
    {κ : Type _} {κ' : Type _} (P : ι → Clause Symbol) (Q : ι' → Clause Symbol)
    (R : κ → Clause Symbol) (S : κ' → Clause Symbol) (c : Symbol)
    (h : GroundEquivalent P Q) (A B : Symbol → Prop) (f : Symbol → Symbol) :
    GroundEquivalent
      (Execution.resolvent (add (relabel f (Execution.resolvent (add P R) A .closed)) S) B .closed)
      (Execution.resolvent (add (relabel f (Execution.resolvent (add Q R) A .closed)) S) B .closed) :=
  contextual_ground_congruence _ _ S c ((contextual_ground_congruence P Q R c h A).relabel c f) B

end GroundSemantics
end TranscendentalSyntax
