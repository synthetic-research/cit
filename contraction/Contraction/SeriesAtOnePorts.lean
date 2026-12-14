import Contraction.SeriesAtOneSupport

/-!
# Literal-only port relabelling at one

A port permutation acts only on signed literal heads, not on the
symbols occurring inside terms. This is the relabelling of Part III,
not the earlier relabelling of interaction instances.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe u v
variable {Symbol : Type v}

def portLiteral (f : Symbol → Symbol) (a : Literal Symbol) : Literal Symbol :=
  { a with symbol := f a.symbol }

def portItem (f : Symbol → Symbol) : Item Symbol → Item Symbol
  | .term t => .term t
  | .literal a => .literal (portLiteral f a)

def portClause (f : Symbol → Symbol) (L : Clause Symbol) : Clause Symbol :=
  L.map (portItem f)

@[simp] theorem portItem_subst (f : Symbol → Symbol) (μ : Nat → Term Symbol)
    (x : Item Symbol) :
    portItem f (x.subst μ) = (portItem f x).subst μ := by
  cases x <;> rfl

@[simp] theorem portItem_rename (f : Symbol → Symbol) (g : Nat → Nat)
    (x : Item Symbol) :
    portItem f (x.rename g) = (portItem f x).rename g :=
  portItem_subst f _ x

@[simp] theorem portLiteral_inverse (p : Equiv.Perm Symbol) (a : Literal Symbol) :
    portLiteral p.symm (portLiteral p a) = a := by
  cases a
  simp [portLiteral]

@[simp] theorem portItem_inverse (p : Equiv.Perm Symbol) (x : Item Symbol) :
    portItem p.symm (portItem p x) = x := by
  cases x <;> simp [portItem]

@[simp] theorem portClause_inverse (p : Equiv.Perm Symbol) (L : Clause Symbol) :
    portClause p.symm (portClause p L) = L := by
  unfold portClause
  rw [List.map_map]
  have he : portItem p.symm ∘ portItem p = id := funext (portItem_inverse p)
  rw [he, List.map_id]

/-- Port relabelling respects the exact variable-renaming and
position-permutation quotient. -/
theorem portClause_variant (f : Symbol → Symbol) {L K : Clause Symbol}
    (h : Contraction.Variant L K) :
    Contraction.Variant (portClause f L) (portClause f K) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, ?_⟩
  unfold portClause
  rw [List.map_map]
  have he : Item.rename σ ∘ portItem f = portItem f ∘ Item.rename σ :=
    funext fun x => (portItem_rename f σ x).symm
  rw [he, ← List.map_map]
  exact hσ.map (portItem f)

def portConfiguration (f : Symbol → Symbol) :
    Configuration Symbol → Configuration Symbol :=
  Quotient.lift (fun L => Configuration.mk (portClause f L))
    (fun _ _ h => Configuration.mk_eq_mk.2 (portClause_variant f h))

@[simp] theorem portConfiguration_mk (f : Symbol → Symbol) (L : Clause Symbol) :
    portConfiguration f (Configuration.mk L) = Configuration.mk (portClause f L) := rfl

def portConfigurationEquiv (p : Equiv.Perm Symbol) :
    Configuration Symbol ≃ Configuration Symbol where
  toFun := portConfiguration p
  invFun := portConfiguration p.symm
  left_inv C := by
    obtain ⟨L, rfl⟩ := Configuration.mk_surjective C
    exact congrArg Configuration.mk (portClause_inverse p L)
  right_inv C := by
    obtain ⟨L, rfl⟩ := Configuration.mk_surjective C
    change Configuration.mk (portClause p (portClause p.symm L)) = Configuration.mk L
    simpa only [Equiv.symm_symm] using congrArg Configuration.mk (portClause_inverse p.symm L)

/-- Push a series along the permutation of configurations. -/
def portSeries (p : Equiv.Perm Symbol) (S : SeriesAtOne Symbol) :
    SeriesAtOne Symbol :=
  fun C => S ((portConfigurationEquiv p).symm C)

@[simp] theorem portSeries_apply (p : Equiv.Perm Symbol) (S : SeriesAtOne Symbol)
    (C : Configuration Symbol) :
    portSeries p S (portConfigurationEquiv p C) = S C := by
  simp [portSeries]

theorem portSeries_add (p : Equiv.Perm Symbol) (S T : SeriesAtOne Symbol) :
    portSeries p (S + T) = portSeries p S + portSeries p T := rfl

/-- Complementarity uses equality of literal heads and unifiability
of their unchanged term arguments. -/
theorem portLiteral_complementary (p : Equiv.Perm Symbol) (a b : Literal Symbol) :
    (portLiteral p a).Complementary (portLiteral p b) ↔ a.Complementary b := by
  constructor
  · rintro ⟨hs, hf, h⟩
    exact ⟨hs, p.injective hf, h⟩
  · rintro ⟨hs, hf, h⟩
    exact ⟨hs, congrArg p hf, h⟩

section Interactions

variable {ι : Type u} (f : Symbol → Symbol) (P : ι → Clause Symbol)
  (δ : TranscendentalSyntax.Interaction ι)

theorem port_interaction_item (o : Occurrence) :
    δ.item (portClause f ∘ P) o = (δ.item P o).map (portItem f) := by
  unfold TranscendentalSyntax.Interaction.item
  cases δ.instances[o.inst]? <;> simp [portClause]

theorem port_interaction_literal (o : Occurrence) :
    δ.literal (portClause f ∘ P) o = (δ.literal P o).map (portLiteral f) := by
  unfold TranscendentalSyntax.Interaction.literal
  rw [port_interaction_item]
  cases h : δ.item P o with
  | none => rfl
  | some x => cases x <;> rfl

theorem port_interaction_argument (o : Occurrence) :
    δ.argument (portClause f ∘ P) o = δ.argument P o := by
  unfold TranscendentalSyntax.Interaction.argument
  rw [port_interaction_literal]
  cases δ.literal P o <;> rfl

theorem port_interaction_equations :
    δ.equations (portClause f ∘ P) = δ.equations P := by
  unfold TranscendentalSyntax.Interaction.equations
  simp only [port_interaction_argument]

theorem port_interaction_occurrences :
    δ.occurrences (portClause f ∘ P) = δ.occurrences P := by
  unfold TranscendentalSyntax.Interaction.occurrences
  congr 1
  funext n
  cases δ.instances[n]? <;> simp [portClause]

theorem port_interaction_unlinked :
    δ.unlinked (portClause f ∘ P) = δ.unlinked P := by
  unfold TranscendentalSyntax.Interaction.unlinked
  rw [port_interaction_occurrences]

/-- No change to the equation list, hence none to the chosen
principal unifier; the residual differs only at literal heads. -/
theorem port_interaction_resolventWith (μ : Nat → Term Symbol) :
    δ.resolventWith (portClause f ∘ P) μ =
      portClause f (δ.resolventWith P μ) := by
  unfold TranscendentalSyntax.Interaction.resolventWith
  rw [port_interaction_unlinked]
  unfold portClause
  rw [List.map_filterMap]
  congr 1
  funext o
  rw [port_interaction_item]
  cases δ.item P o <;> simp [portItem_subst, portItem_rename]

theorem port_interaction_resolvent [DecidableEq Symbol] :
    δ.resolvent (portClause f ∘ P) = portClause f (δ.resolvent P) := by
  unfold TranscendentalSyntax.Interaction.resolvent
  rw [TranscendentalSyntax.Interaction.unifier_congr (port_interaction_equations f P δ),
    port_interaction_resolventWith]

end Interactions

section Acceptance

variable {ι : Type u} (p : Equiv.Perm Symbol) (P : ι → Clause Symbol)
  (A : Symbol → Prop) (δ : TranscendentalSyntax.Interaction ι)

/-- The new selection is the image of the old one. The actual
instance list and link list are unchanged. -/
theorem port_accepted_iff :
    δ.Accepted (portClause p ∘ P) (fun s => A (p.symm s)) .closed ↔
      δ.Accepted P A .closed := by
  constructor
  · intro h
    refine ⟨⟨h.admissible.nonempty, ?_, h.admissible.disjoint,
      h.admissible.connected⟩, ?_, ?_⟩
    · intro l hl
      obtain ⟨a, b, ha, hb, hs, hab⟩ := h.admissible.complementary l hl
      rw [port_interaction_literal] at ha hb
      obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.1 ha
      obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 hb
      exact ⟨a₀, b₀, ha₀, hb₀, by simpa [portLiteral] using hs,
        (portLiteral_complementary p a₀ b₀).1 hab⟩
    · simpa only [TranscendentalSyntax.Interaction.Solvable, port_interaction_equations] using h.solvable
    · intro o a ha hs
      have hl : δ.literal (portClause p ∘ P) o = some (portLiteral p a) := by
        rw [port_interaction_literal, ha]
        rfl
      exact h.complete o _ hl (by simpa [Completion.Requires, portLiteral] using hs)
  · intro h
    refine ⟨⟨h.admissible.nonempty, ?_, h.admissible.disjoint,
      h.admissible.connected⟩, ?_, ?_⟩
    · intro l hl
      obtain ⟨a, b, ha, hb, hs, hab⟩ := h.admissible.complementary l hl
      refine ⟨portLiteral p a, portLiteral p b, ?_, ?_, ?_,
        (portLiteral_complementary p a b).2 hab⟩
      · rw [port_interaction_literal, ha]; rfl
      · rw [port_interaction_literal, hb]; rfl
      · simpa [portLiteral] using hs
    · simpa only [TranscendentalSyntax.Interaction.Solvable, port_interaction_equations] using h.solvable
    · intro o a ha hs
      rw [port_interaction_literal] at ha
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ha
      exact h.complete o b hb (by simpa [Completion.Requires, portLiteral] using hs)

end Acceptance

end SeriesAtOne
end Contraction
