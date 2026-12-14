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
  change (δ.item (portClause f ∘ P) o).map (fun x => (x.rename (slot o.inst)).subst μ) =
    ((δ.item P o).map (fun x => (x.rename (slot o.inst)).subst μ)).map (portItem f)
  rw [port_interaction_item f P δ o]
  cases δ.item P o with
  | none => rfl
  | some x =>
    change some (((portItem f x).rename (slot o.inst)).subst μ) =
      some (portItem f ((x.rename (slot o.inst)).subst μ))
    rw [portItem_subst, portItem_rename]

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


section WeightedTransport

variable {ι : Type u} (p : Equiv.Perm Symbol) (P : ι → Clause Symbol)
  (A : Symbol → Prop)

/-- The same numbered interactions and the same isomorphism
relation define the relabelled execution classes. -/
def portExecutionEquiv :
    Execution P A .closed ≃
      Execution (portClause p ∘ P) (fun s => A (p.symm s)) .closed :=
  Quotient.congr (Equiv.subtypeEquivRight fun δ => (port_accepted_iff p P A δ).symm)
    fun _ _ => Iff.rfl

theorem portExecutionEquiv_mk (δ : TranscendentalSyntax.Interaction ι)
    (h : δ.Accepted P A .closed) :
    portExecutionEquiv p P A (Execution.mk P A .closed δ h) =
      Execution.mk (portClause p ∘ P) (fun s => A (p.symm s)) .closed δ
        ((port_accepted_iff p P A δ).2 h) := rfl

theorem portExecutionEquiv_weight (w : ι → ℝ≥0∞) (c : Execution P A .closed) :
    groupoidWeight w (Execution.rep (portClause p ∘ P) (fun s => A (p.symm s)) .closed
      (portExecutionEquiv p P A c)) =
      groupoidWeight w (Execution.rep P A .closed c) := by
  induction c using Quotient.inductionOn with
  | h δ =>
    change groupoidWeight w (Execution.rep (portClause p ∘ P) (fun s => A (p.symm s)) .closed
      (portExecutionEquiv p P A (Execution.mk P A .closed δ.1 δ.2))) =
      groupoidWeight w (Execution.rep P A .closed (Execution.mk P A .closed δ.1 δ.2))
    rw [portExecutionEquiv_mk, native_groupoidWeight_rep_mk, native_groupoidWeight_rep_mk]

theorem portExecutionEquiv_residual [DecidableEq Symbol] (c : Execution P A .closed) :
    Configuration.mk (Execution.resolvent (portClause p ∘ P) (fun s => A (p.symm s)) .closed
      (portExecutionEquiv p P A c)) =
      portConfigurationEquiv p (Configuration.mk (Execution.resolvent P A .closed c)) := by
  induction c using Quotient.inductionOn with
  | h δ =>
    change Configuration.mk (Execution.resolvent (portClause p ∘ P) (fun s => A (p.symm s)) .closed
      (portExecutionEquiv p P A (Execution.mk P A .closed δ.1 δ.2))) =
      portConfigurationEquiv p (Configuration.mk (Execution.resolvent P A .closed
        (Execution.mk P A .closed δ.1 δ.2)))
    rw [portExecutionEquiv_mk, residualConfiguration_mk, residualConfiguration_mk,
      port_interaction_resolvent]
    rfl

/-- Restrict the class bijection to corresponding residual fibres. -/
def portResidualEquiv [DecidableEq Symbol] (C : Configuration Symbol) :
    {c : Execution P A .closed // Configuration.mk (Execution.resolvent P A .closed c) = C} ≃
    {c : Execution (portClause p ∘ P) (fun s => A (p.symm s)) .closed //
      Configuration.mk (Execution.resolvent (portClause p ∘ P) (fun s => A (p.symm s)) .closed c) =
        portConfigurationEquiv p C} :=
  (portExecutionEquiv p P A).subtypeEquiv (fun c => by
    rw [portExecutionEquiv_residual]
    exact ⟨fun h => congrArg (portConfigurationEquiv p) h,
        fun h => (portConfigurationEquiv p).injective h⟩)

/-- Indexed weighted execution commutes with literal-head permutations. -/
theorem executeIndexed_port [DecidableEq Symbol] (w : ι → ℝ≥0∞) :
    executeIndexed (portClause p ∘ P) w (fun s => A (p.symm s)) =
      portSeries p (executeIndexed P w A) := by
  funext D
  obtain ⟨C, rfl⟩ := (portConfigurationEquiv p).surjective D
  rw [portSeries_apply]
  unfold executeIndexed
  let e := portResidualEquiv p P A C
  calc
    _ = ∑' c : {c : Execution P A .closed //
          Configuration.mk (Execution.resolvent P A .closed c) = C},
        groupoidWeight w (Execution.rep (portClause p ∘ P) (fun s => A (p.symm s)) .closed
          (e c).1) :=
      (e.tsum_eq (fun c : {c : Execution (portClause p ∘ P) (fun s => A (p.symm s)) .closed //
        Configuration.mk (Execution.resolvent (portClause p ∘ P)
          (fun s => A (p.symm s)) .closed c) = portConfigurationEquiv p C} =>
          groupoidWeight w (Execution.rep (portClause p ∘ P)
            (fun s => A (p.symm s)) .closed c.1))).symm
    _ = _ := tsum_congr fun c => portExecutionEquiv_weight p P A w c.1

end WeightedTransport

/-- Port transport commutes with aggregation of an indexed presentation. -/
theorem present_port {ι : Type u} (p : Equiv.Perm Symbol)
    (P : ι → Clause Symbol) (w : ι → ℝ≥0∞) :
    present (portClause p ∘ P) w = portSeries p (present P w) := by
  funext D
  obtain ⟨C, rfl⟩ := (portConfigurationEquiv p).surjective D
  rw [portSeries_apply]
  unfold present
  let e : {i : ι // Configuration.mk (P i) = C} ≃
      {i : ι // Configuration.mk ((portClause p ∘ P) i) = portConfigurationEquiv p C} :=
    Equiv.subtypeEquivRight fun i =>
      ⟨fun h => congrArg (portConfigurationEquiv p) h,
        fun h => (portConfigurationEquiv p).injective h⟩
  exact (e.tsum_eq (fun i : {i : ι //
    Configuration.mk ((portClause p ∘ P) i) = portConfigurationEquiv p C} => w i.1)).symm

/-- **Weighted execution equivariance at one.** In particular
literal-head transport does not change any interaction weight,
even with infinite coefficients. -/
theorem execute_port [DecidableEq Symbol] (p : Equiv.Perm Symbol)
    (S : SeriesAtOne Symbol) (A : Symbol → Prop) :
    execute (portSeries p S) (fun s => A (p.symm s)) = portSeries p (execute S A) := by
  have h := executeIndexed_port p representative A S
  rw [executeIndexed_present, present_port, present_representative] at h
  exact h



/-- Only the literal heads occurring in a clause constrain a
relabelling. Symbols inside plain terms and arguments are untouched. -/
theorem portClause_congr (f g : Symbol → Symbol) (L : Clause Symbol)
    (h : ∀ a : Literal Symbol, Item.literal a ∈ L → f a.symbol = g a.symbol) :
    portClause f L = portClause g L := by
  unfold portClause
  apply List.map_congr_left
  intro x hx
  cases x with
  | term t => rfl
  | literal a =>
    change Item.literal (portLiteral f a) = Item.literal (portLiteral g a)
    simp only [portLiteral, h a hx]

/-- Permutations agreeing on every actual nonzero source literal
give identical transported series. Zero coefficients do not constrain
the choice of extension. -/
theorem portSeries_congr (p q : Equiv.Perm Symbol) (S : SeriesAtOne Symbol)
    (h : ∀ C, S C ≠ 0 → ∀ a : Literal Symbol,
      Item.literal a ∈ representative C → p a.symbol = q a.symbol) :
    portSeries p S = portSeries q S := by
  have he := present_congr_of_ne_zero (portClause p ∘ representative)
    (portClause q ∘ representative) S (fun C hC =>
      congrArg Configuration.mk (portClause_congr p q (representative C) (h C hC)))
  rw [present_port, present_port, present_representative] at he
  exact he

theorem portSeries_congr_of_signedSupport (p q : Equiv.Perm Symbol)
    (S : SeriesAtOne Symbol) (D : Symbol → Sign → Prop)
    (hS : SignedSupport S D) (h : ∀ s t, D s t → p s = q s) :
    portSeries p S = portSeries q S :=
  portSeries_congr p q S (fun C hC a ha => h a.symbol a.sign (hS C hC a ha))

theorem portItem_comp (f g : Symbol → Symbol) (x : Item Symbol) :
    portItem g (portItem f x) = portItem (g ∘ f) x := by
  cases x <;> rfl

theorem portClause_comp (f g : Symbol → Symbol) (L : Clause Symbol) :
    portClause g (portClause f L) = portClause (g ∘ f) L := by
  unfold portClause
  rw [List.map_map]
  exact congrArg (fun k => L.map k) (funext (portItem_comp f g))

theorem portConfiguration_comp (f g : Symbol → Symbol) (C : Configuration Symbol) :
    portConfiguration g (portConfiguration f C) = portConfiguration (g ∘ f) C := by
  obtain ⟨L, rfl⟩ := Configuration.mk_surjective C
  exact congrArg Configuration.mk (portClause_comp f g L)

theorem portSeries_comp (p q : Equiv.Perm Symbol) (S : SeriesAtOne Symbol) :
    portSeries q (portSeries p S) = portSeries (p.trans q) S := by
  funext C
  obtain ⟨D, rfl⟩ := (portConfigurationEquiv (p.trans q)).surjective C
  have he : portConfigurationEquiv (p.trans q) D =
      portConfigurationEquiv q (portConfigurationEquiv p D) :=
    (portConfiguration_comp p q D).symm
  rw [portSeries_apply, he, portSeries_apply, portSeries_apply]

/-- A finite injective prescription extends to a permutation of the
ambient alphabet. The extension fixes every symbol outside the finite
union of the domain and image. This is the finite extension argument
of Configuration.exists_perm_extend, with no restriction to Nat. -/
theorem exists_portPerm_extend
    {S V : Finset Symbol} {f : Symbol → Symbol}
    (hSV : S ⊆ V) (hfV : ∀ x ∈ S, f x ∈ V) (hf : Set.InjOn f S) :
    ∃ p : Equiv.Perm Symbol, (∀ x ∈ S, p x = f x) ∧ ∀ x ∉ V, p x = x := by
  classical
  let e : {a : V // (a : Symbol) ∈ S} ≃ {a : V // (a : Symbol) ∈ S.image f} :=
    Equiv.ofBijective (fun a => ⟨⟨f a.1, hfV _ a.2⟩, Finset.mem_image_of_mem f a.2⟩)
      ⟨fun a b h => by
        have h' : f a.1.1 = f b.1.1 :=
          congrArg (fun c : {a : V // (a : Symbol) ∈ S.image f} => c.1.1) h
        exact Subtype.ext (Subtype.ext (hf a.2 b.2 h')),
       fun b => by
        obtain ⟨x, hx, hfx⟩ := Finset.mem_image.1 b.2
        exact ⟨⟨⟨x, hSV hx⟩, hx⟩, Subtype.ext (Subtype.ext hfx)⟩⟩
  refine ⟨Equiv.Perm.ofSubtype e.extendSubtype, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ (hSV hx),
      Equiv.extendSubtype_apply_of_mem e ⟨x, hSV hx⟩ hx]
    rfl
  · exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hx


/-- Relabelling by the identity permutation has no effect. -/
theorem portSeries_refl (S : SeriesAtOne Symbol) :
    portSeries (Equiv.refl Symbol) S = S := by
  funext C
  obtain ⟨L, rfl⟩ := Configuration.mk_surjective C
  change S (Configuration.mk (portClause (Equiv.refl Symbol).symm L)) =
    S (Configuration.mk L)
  have he : portItem (Equiv.refl Symbol).symm = id := by
    funext x
    cases x <;> rfl
  unfold portClause
  rw [he, List.map_id]

/-- Changing the names of internal ports is unobservable when every
possibly surviving signed source port is fixed. This is the
fresh-cut invariance law in a common ambient alphabet. -/
theorem execute_port_fixed_external [DecidableEq Symbol]
    (p : Equiv.Perm Symbol) (S : SeriesAtOne Symbol) (A : Symbol → Prop)
    (D : Symbol → Sign → Prop) (hS : SignedSupport S D)
    (hfix : ∀ s t, D s t → ¬ A s → p s = s) :
    execute (portSeries p S) (fun s => A (p.symm s)) = execute S A := by
  rw [execute_port]
  calc
    _ = portSeries (Equiv.refl Symbol) (execute S A) :=
      portSeries_congr_of_signedSupport p (Equiv.refl Symbol) (execute S A)
        (fun s t => D s t ∧ ¬ A s) (execute_signedSupport S A D hS)
        (fun s t h => hfix s t h.1 h.2)
    _ = _ := portSeries_refl _


/-- Relabelling transports signed support along the inverse port map. -/
theorem portSeries_signedSupport (p : Equiv.Perm Symbol)
    (S : SeriesAtOne Symbol) (D : Symbol → Sign → Prop)
    (hS : SignedSupport S D) :
    SignedSupport (portSeries p S) (fun s t => D (p.symm s) t) := by
  intro C hC a ha
  obtain ⟨K, rfl⟩ := (portConfigurationEquiv p).surjective C
  rw [portSeries_apply] at hC
  have he : Configuration.mk (representative (portConfigurationEquiv p K)) =
      Configuration.mk (portClause p (representative K)) := by
    rw [mk_representative, ← portConfiguration_mk, mk_representative]
    rfl
  have hv := configuration_eq_iff_clauseVariant.1 he
  obtain ⟨b, hb, hs, ht⟩ := instanceOf_signed_symbol hv.1 ha
  unfold portClause at hb
  obtain ⟨x, hx, he⟩ := List.mem_map.1 hb
  cases x with
  | term t => cases he
  | literal d =>
    have hd : portLiteral p d = b := Item.literal.inj he
    have hs' : p d.symbol = a.symbol := by
      rw [← hd] at hs
      exact hs
    have ht' : d.sign = a.sign := by
      rw [← hd] at ht
      exact ht
    have hds : p.symm a.symbol = d.symbol := by
      rw [← hs', Equiv.symm_apply_apply]
    rw [hds, ← ht']
    exact hS K hC d hx

end SeriesAtOne
end Contraction
