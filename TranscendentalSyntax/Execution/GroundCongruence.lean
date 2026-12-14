import TranscendentalSyntax.Execution.GroundClasses
import TranscendentalSyntax.Execution.Reindexing

/-!
# Ground support is a congruence for closed execution

The indexed source may contain duplicate clauses, or infinitely many
indices. At support level neither an injective nor a surjective index
map is needed. The existing clause-variant correspondence moves item
positions before reindexing; this preserves matching multiplicities
inside each clause but does not assert equality of interaction counts.
-/
namespace TranscendentalSyntax
namespace GroundSemantics

universe u u' u'' v
variable {ι : Type u} {ι' : Type u'} {ι'' : Type u''} {Symbol : Type v}

/-- One-way replacement of indices with exactly the same clauses.
Closed completion does not need surjectivity of the index map. -/
theorem accepted_reindex_closed {P : ι → Clause Symbol} {Q : ι' → Clause Symbol}
    {e : ι → ι'} (he : ∀ i, Q (e i) = P i) (A : Symbol → Prop)
    (δ : Interaction ι) (h : δ.Accepted P A .closed) :
    (δ.reindex e).Accepted Q A .closed := by
  refine ⟨(Interaction.admissible_reindex_iff he A δ).mpr h.admissible,
    (Interaction.solvable_reindex_iff he δ).mpr h.solvable,?_⟩
  intro o a ho hs
  rw [Interaction.literal_reindex he] at ho
  exact h.complete o a ho hs

/-- Support is monotone under arbitrary source coverage by variants.
The chosen index map may identify distinct source indices. -/
theorem symbolic_support_variant_mono [DecidableEq Symbol]
    (P : ι → Clause Symbol) (Q : ι' → Clause Symbol)
    (cover : ∀ i, ∃ j, Clause.Variant (P i) (Q j))
    (A : Symbol → Prop) (D : Clause Symbol) :
    SymbolicSupport P A D → SymbolicSupport Q A D := by
  classical
  let e : ι → ι' := fun i => Classical.choose (cover i)
  let R : ι → Clause Symbol := fun i => Q (e i)
  have hv : ∀ i, Clause.Variant (P i) (R i) :=
    fun i => Classical.choose_spec (cover i)
  let B := Execution.Correspondence.ofVariant hv A .closed
  rintro ⟨δ,ha,hD⟩
  let γ := B.toFun δ
  have hγ : γ.Accepted R A .closed := B.accepted_toFun δ ha
  have hg : GroundInstance (γ.resolvent R) D :=
    (ground_instance_variant (B.resolvent_toFun δ ha)).mpr hD
  have he : ∀ i, Q (e i) = R i := fun _ => rfl
  refine ⟨γ.reindex e,accepted_reindex_closed he A γ hγ,?_⟩
  rw [Interaction.resolvent_reindex he]
  exact hg

/-- Ground source support, modulo permutation of whole clauses. -/
def SourceGroundSupport (P : ι → Clause Symbol) (D : Clause Symbol) : Prop :=
  ∃ i, GroundInstance (P i) D

def GroundIncludes (P : ι → Clause Symbol) (Q : ι' → Clause Symbol) : Prop :=
  ∀ D, SourceGroundSupport P D → SourceGroundSupport Q D

def GroundEquivalent (P : ι → Clause Symbol) (Q : ι' → Clause Symbol) : Prop :=
  ∀ D, SourceGroundSupport P D ↔ SourceGroundSupport Q D

theorem GroundEquivalent.refl (P : ι → Clause Symbol) : GroundEquivalent P P :=
  fun _ => Iff.rfl

theorem GroundEquivalent.symm {P : ι → Clause Symbol} {Q : ι' → Clause Symbol}
    (h : GroundEquivalent P Q) : GroundEquivalent Q P :=
  fun D => (h D).symm

theorem GroundEquivalent.trans {P : ι → Clause Symbol} {Q : ι' → Clause Symbol}
    {R : ι'' → Clause Symbol} (h : GroundEquivalent P Q) (h' : GroundEquivalent Q R) :
    GroundEquivalent P R := fun D => (h D).trans (h' D)

theorem grounded_variant_cover (P : ι → Clause Symbol) (Q : ι' → Clause Symbol)
    (c : Symbol) (h : GroundIncludes P Q) :
    ∀ i : GroundIndex ι Symbol, ∃ j : GroundIndex ι' Symbol,
      Clause.Variant (programme P i) (programme Q j) := by
  intro i
  have hi : SourceGroundSupport P (programme P i) :=
    ⟨i.index,(ground_instance_iff c _ _).mpr ⟨i.assignment,i.ground,List.Perm.refl _⟩⟩
  obtain ⟨j,hj⟩ := h _ hi
  obtain ⟨ρ,hρ,hperm⟩ := (ground_instance_iff c _ _).mp hj
  exact ⟨⟨j,ρ,hρ⟩,Clause.Variant.of_perm hperm.symm⟩

/-- The ground-source execution has ground residuals, so an additional
grounding changes nothing except the allowed item permutation. -/
theorem ground_support_symbolic_iff [DecidableEq Symbol] (P : ι → Clause Symbol)
    (c : Symbol) (A : Symbol → Prop) (D : Clause Symbol) :
    GroundSupport P A D ↔ SymbolicSupport (programme P) A D := by
  constructor
  · rintro ⟨δ,hδ,hp⟩
    refine ⟨δ,hδ,(ground_instance_iff c _ _).mpr ⟨constantSub c,constant_ground c,?_⟩⟩
    rw [ground_resolvent P c δ]
    exact hp
  · rintro ⟨δ,hδ,hD⟩
    exact ⟨δ,hδ,ground_perm_of_instance (ground_resolvent P c δ) hD.2⟩

/-- Every observable ground result of P is a result of Q when every
ground source clause of P is covered by Q. No finite-source hypothesis. -/
theorem class_support_mono [DecidableEq Symbol]
    (P : ι → Clause Symbol) (Q : ι' → Clause Symbol) (c : Symbol)
    (h : GroundIncludes P Q) (A : Symbol → Prop) (D : Clause Symbol) :
    ClassGroundSupport P A D → ClassGroundSupport Q A D := by
  intro hs
  have hp := (support_commutes P c A D).mp ((symbolic_class_iff P A D).mpr hs)
  have hs' := (ground_support_symbolic_iff P c A D).mp hp
  have hq := symbolic_support_variant_mono (programme P) (programme Q)
    (grounded_variant_cover P Q c h) A D hs'
  exact (symbolic_class_iff Q A D).mp
    ((support_commutes Q c A D).mpr ((ground_support_symbolic_iff Q c A D).mpr hq))

/-- Closed execution preserves ground equivalence on its actual
quotient carrier, not only for a fixed source indexing. -/
theorem execution_ground_congruence [DecidableEq Symbol]
    (P : ι → Clause Symbol) (Q : ι' → Clause Symbol) (c : Symbol)
    (h : GroundEquivalent P Q) (A : Symbol → Prop) :
    GroundEquivalent (Execution.resolvent P A .closed) (Execution.resolvent Q A .closed) :=
  fun D => ⟨class_support_mono P Q c (fun C => (h C).mp) A D,
    class_support_mono Q P c (fun C => (h C).mpr) A D⟩

/-- Programme addition is a disjoint union of source indices. -/
def add (P : ι → Clause Symbol) (Q : ι' → Clause Symbol) :
    ι ⊕ ι' → Clause Symbol := Sum.elim P Q

theorem source_add_iff (P : ι → Clause Symbol) (Q : ι' → Clause Symbol)
    (D : Clause Symbol) :
    SourceGroundSupport (add P Q) D ↔ SourceGroundSupport P D ∨ SourceGroundSupport Q D := by
  constructor
  · rintro ⟨i,hi⟩
    cases i with
    | inl i => exact Or.inl ⟨i,hi⟩
    | inr j => exact Or.inr ⟨j,hi⟩
  · rintro (⟨i,hi⟩ | ⟨j,hj⟩)
    · exact ⟨Sum.inl i,hi⟩
    · exact ⟨Sum.inr j,hj⟩

theorem GroundEquivalent.add {κ : Type _} {κ' : Type _}
    {P : ι → Clause Symbol} {Q : ι' → Clause Symbol}
    {R : κ → Clause Symbol} {S : κ' → Clause Symbol}
    (h : GroundEquivalent P Q) (h' : GroundEquivalent R S) :
    GroundEquivalent (add P R) (add Q S) := by
  intro D
  rw [source_add_iff,source_add_iff,h D,h' D]

theorem contextual_ground_congruence [DecidableEq Symbol]
    (P : ι → Clause Symbol) (Q : ι' → Clause Symbol)
    (R : ι'' → Clause Symbol) (c : Symbol) (h : GroundEquivalent P Q)
    (A : Symbol → Prop) :
    GroundEquivalent (Execution.resolvent (add P R) A .closed)
      (Execution.resolvent (add Q R) A .closed) :=
  execution_ground_congruence _ _ c (h.add (GroundEquivalent.refl R)) A

end GroundSemantics
end TranscendentalSyntax
