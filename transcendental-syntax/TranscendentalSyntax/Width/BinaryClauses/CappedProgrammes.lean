import TranscendentalSyntax.Width.BinaryClauses.Execution
import TranscendentalSyntax.Execution.Reindexing
import TranscendentalSyntax.Interactions.Connectivity

/-!
# Executions of programmes of capped clauses

Theorem 3.2 (RES-012), "Two compact closed subcategories", of Paper IV (Resources), the step
*Composition* of its proof: let the clauses of a programme at the instances of an interaction be
each the empty clause `[ ]` or a balanced flow of rank at most `k`, for `k ≤ 2`, with its two
literals in either order (`CappedClause k`). If the interaction is accepted under closure, its
resolvent is again `[ ]` or such a flow (`accepted_cappedClause`), and so is the residual of
every class of the execution of a programme of such clauses (`execution_cappedClause`).

`accepted_capped` (`Width/BinaryClauses/Execution.lean`) proves this for the programmes of flows,
`programme F`, with the negative literal first. The proof here reduces to it:

* an instance of `[ ]` has no literal, hence no link; the interaction being connected, it is the
  only instance (`Interaction.mem_of_closed`), so the interaction has no occurrence and its
  resolvent is `[ ]` (`occurrences_eq_nil_of_empty`);
* otherwise every instance is a flow up to the order of its two literals. The interaction is
  read over the indices of its instances (`Interaction.reindex`, a subtype of the indices),
  its clauses are permuted into flows with the negative literal first
  (`Execution.Correspondence.ofRenaming`), and the resolvent is a variant of a resolvent of
  flows, which `accepted_capped` bounds;
  capped clauses are closed under variants (`CappedClause.of_variant`).

Uses, from the core: `CappedClause`, `accepted_capped`, `programme`, `Flow`;
`Interaction.reindex` with `admissible_reindex_iff`, `solvable_reindex_iff`,
`literal_reindex`, `resolvent_reindex`; `Execution.Correspondence.ofRenaming`;
`Clause.Variant.renaming`; `Interaction.mem_of_closed`; `Interaction.mem_occurrences_iff`,
`Interaction.item_eq_some`, `Interaction.literal_eq_some`, `Interaction.mem_endpoints`;
`ResourceClosure.linear_of_mutual`, `ResourceClosure.Profile.subst`,
`ResourceOverlay.holes_eq_of_instances`.
-/

namespace TranscendentalSyntax
namespace ResourceInteraction

open ResourcePath ResourceOverlay ResourceClosure FiniteUnification

universe u v w
variable {ι : Type u} {Symbol : Type v}

/-- **Capped clauses are closed under variants**: a variant of `[ ]` is `[ ]`, and a variant of a
balanced flow of rank at most `k` is such a flow. -/
theorem CappedClause.of_variant {k : Nat} {C C' : Clause Symbol} (h : CappedClause k C)
    (hv : Clause.Variant C C') : CappedClause k C' := by
  obtain ⟨⟨ρ, hρ⟩, ⟨σ, hσ⟩⟩ := hv
  rcases h with rfl | ⟨a, b, ha, hb, hcap, hp⟩
  · exact Or.inl (List.nil_perm.mp (by simpa [Clause.subst] using hρ))
  · have h₁ : (C.subst ρ).Perm [Item.literal (a.subst ρ), Item.literal (b.subst ρ)] := by
      simpa [Clause.subst, Item.subst] using hp.map (Item.subst ρ)
    have hC' : C'.Perm [Item.literal (a.subst ρ), Item.literal (b.subst ρ)] := hρ.symm.trans h₁
    have h₂ : (C'.subst σ).Perm
        [Item.literal ((a.subst ρ).subst σ), Item.literal ((b.subst ρ).subst σ)] := by
      simpa [Clause.subst, Item.subst] using hC'.map (Item.subst σ)
    have h₃ := h₂.symm.trans (hσ.trans hp)
    have hm₁ : Item.literal ((a.subst ρ).subst σ) ∈ [Item.literal a, Item.literal b] :=
      h₃.subset (by simp)
    have hm₂ : Item.literal ((b.subst ρ).subst σ) ∈ [Item.literal a, Item.literal b] :=
      h₃.subset (by simp)
    simp only [List.mem_cons, Item.literal.injEq, List.not_mem_nil, or_false] at hm₁ hm₂
    have haa : (a.subst ρ).subst σ = a := by
      rcases hm₁ with e | e
      · exact e
      · have := congrArg Literal.sign e
        simp [ha, hb] at this
    have hbb : (b.subst ρ).subst σ = b := by
      rcases hm₂ with e | e
      · have := congrArg Literal.sign e
        simp [ha, hb] at this
      · exact e
    have hA : (a.arg.subst ρ).subst σ = a.arg := by
      simpa using congrArg Literal.arg haa
    have hB : (b.arg.subst ρ).subst σ = b.arg := by
      simpa using congrArg Literal.arg hbb
    have hhA := holes_eq_of_instances ρ σ rfl hA
    have hhB := holes_eq_of_instances ρ σ rfl hB
    refine Or.inr ⟨a.subst ρ, b.subst ρ, by simpa using ha, by simpa using hb,
      ⟨linear_of_mutual ρ σ rfl hA hcap.1, linear_of_mutual ρ σ rfl hB hcap.2.1,
        hcap.2.2.1.subst ρ, ?_, ?_⟩, hC'⟩
    · simp only [Literal.subst_arg]
      rw [← hhA]
      exact hcap.2.2.2.1
    · simp only [Literal.subst_arg]
      rw [← hhB]
      exact hcap.2.2.2.2

/-- **An instance of the empty clause is alone.** In an admissible interaction, an instance whose
clause is `[ ]` carries no link, so, the interaction being connected, it is its only instance,
and the interaction has no occurrence. -/
theorem occurrences_eq_nil_of_empty {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} (ha : δ.Admissible P A) {n : Nat} {i : ι}
    (hn : δ.instances[n]? = some i) (hi : P i = []) : δ.occurrences P = [] := by
  have hno : ∀ o ∈ δ.endpoints, o.inst ≠ n := by
    intro o ho hon
    obtain ⟨l, hl, hol⟩ := Interaction.mem_endpoints.1 ho
    obtain ⟨a, b, h₁, h₂, -⟩ := ha.complementary l hl
    have hlit : ∃ c, δ.literal P o = some c := by
      rcases hol with rfl | rfl
      · exact ⟨a, h₁⟩
      · exact ⟨b, h₂⟩
    obtain ⟨c, hc⟩ := hlit
    obtain ⟨j, hj, hk⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hc)
    rw [hon, hn] at hj
    cases hj
    rw [hi] at hk
    simp at hk
  have hS : ∀ l ∈ δ.links, l.1.inst = n ↔ l.2.inst = n := by
    intro l hl
    have h₁ : l.1 ∈ δ.endpoints := Interaction.mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩
    have h₂ : l.2 ∈ δ.endpoints := Interaction.mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩
    exact ⟨fun h => absurd h (hno _ h₁), fun h => absurd h (hno _ h₂)⟩
  have hlt : n < δ.instances.length := (List.getElem?_eq_some_iff.1 hn).1
  refine List.eq_nil_iff_forall_not_mem.2 fun o ho => ?_
  obtain ⟨x, hx⟩ := Interaction.mem_occurrences_iff.1 ho
  obtain ⟨j, hj, hk⟩ := Interaction.item_eq_some.1 hx
  have hjlt : o.inst < δ.instances.length := (List.getElem?_eq_some_iff.1 hj).1
  have hon : o.inst = n :=
    Interaction.mem_of_closed (S := fun m => m = n) ha.connected hS hlt rfl hjlt
  rw [hon, hn] at hj
  cases hj
  rw [hi] at hk
  simp at hk

/-- Completeness under closure asks nothing of the other indices: it survives reindexing along any
map of indices. -/
theorem complete_reindex_closed {ι' : Type w} {P : ι → Clause Symbol} {Q : ι' → Clause Symbol}
    {e : ι → ι'} (he : ∀ i, Q (e i) = P i) (A : Symbol → Prop) (δ : Interaction ι) :
    (δ.reindex e).Complete Q A .closed ↔ δ.Complete P A .closed := by
  simp only [Interaction.Complete, Interaction.literal_reindex he, Completion.Requires]
  rfl

/-- The interaction over the indices of its own instances: its instances, each with the proof that
it is one. -/
def onInstances (δ : Interaction ι) : Interaction {i // i ∈ δ.instances} where
  instances := δ.instances.attach
  links := δ.links

theorem reindex_onInstances (δ : Interaction ι) : (onInstances δ).reindex Subtype.val = δ := by
  obtain ⟨I, L⟩ := δ
  simp [onInstances, Interaction.reindex]

/-- The flow that a capped clause other than `[ ]` is, with its negative literal first. -/
noncomputable def flowOf {k : Nat} {C : Clause Symbol} (h : CappedClause k C) (hC : C ≠ []) :
    Flow Symbol :=
  have h' : ∃ a b : Literal Symbol, a.sign = .neg ∧ b.sign = .pos ∧ cappedRule k a.arg b.arg ∧
      C.Perm [.literal a, .literal b] := h.resolve_left hC
  ⟨(Classical.choose h').symbol, (Classical.choose (Classical.choose_spec h')).symbol,
    (Classical.choose h').arg, (Classical.choose (Classical.choose_spec h')).arg⟩

theorem flowOf_spec {k : Nat} {C : Clause Symbol} (h : CappedClause k C) (hC : C ≠ []) :
    cappedRule k (flowOf h hC).left (flowOf h hC).right ∧ C.Perm (flowOf h hC).clause := by
  have h' : ∃ a b : Literal Symbol, a.sign = .neg ∧ b.sign = .pos ∧ cappedRule k a.arg b.arg ∧
      C.Perm [.literal a, .literal b] := h.resolve_left hC
  obtain ⟨ha, hb, hcap, hp⟩ := Classical.choose_spec (Classical.choose_spec h')
  refine ⟨hcap, ?_⟩
  have key : ∀ (a : Literal Symbol) (s : Sign), a.sign = s →
      (⟨s, a.symbol, a.arg⟩ : Literal Symbol) = a := by
    rintro ⟨s', c, t⟩ s rfl
    rfl
  simp only [flowOf, Flow.clause]
  rw [key _ _ ha, key _ _ hb]
  exact hp

/-- **Theorem 3.2 (RES-012) of Paper IV, the step *Composition* of its proof, for one accepted
interaction.** If the clause at each instance of an interaction accepted under closure is `[ ]`
or a balanced flow of rank at most `k`, for `k ≤ 2`, with its literals in either order, its
resolvent is `[ ]` or such a flow. -/
theorem accepted_cappedClause [DecidableEq Symbol] {k : Nat} (hk : k ≤ 2)
    {P : ι → Clause Symbol} {A : Symbol → Prop} {δ : Interaction ι}
    (hP : ∀ i ∈ δ.instances, CappedClause k (P i)) (h : δ.Accepted P A .closed) :
    CappedClause k (δ.resolvent P) := by
  by_cases hE : ∃ i ∈ δ.instances, P i = []
  · obtain ⟨i, hi, hPi⟩ := hE
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hi
    have hocc := occurrences_eq_nil_of_empty h.admissible hn hPi
    left
    simp [Interaction.resolvent, Interaction.resolventWith, Interaction.unlinked, hocc]
  · have hE' : ∀ i ∈ δ.instances, P i ≠ [] := fun i hi hPi => hE ⟨i, hi, hPi⟩
    let Q : {i // i ∈ δ.instances} → Clause Symbol := fun i => P i.1
    have he : ∀ i, P (Subtype.val i) = Q i := fun _ => rfl
    have hδ : (onInstances δ).reindex Subtype.val = δ := reindex_onInstances δ
    have hacc : (onInstances δ).Accepted Q A .closed := by
      have h' := h
      rw [← hδ] at h'
      exact ⟨(Interaction.admissible_reindex_iff he A (onInstances δ)).1 h'.admissible,
        (Interaction.solvable_reindex_iff he (onInstances δ)).1 h'.solvable,
        (complete_reindex_closed he A (onInstances δ)).1 h'.complete⟩
    have hres : (onInstances δ).resolvent Q = δ.resolvent P := by
      rw [← Interaction.resolvent_reindex he (onInstances δ), hδ]
    let F : {i // i ∈ δ.instances} → Flow Symbol := fun i => flowOf (hP i.1 i.2) (hE' i.1 i.2)
    have hF : ∀ i, cappedRule k (F i).left (F i).right := fun i =>
      (flowOf_spec (hP i.1 i.2) (hE' i.1 i.2)).1
    have hR : ∀ i, Clause.Renaming (Q i) (programme F i) := fun i => by
      have hp := (flowOf_spec (hP i.1 i.2) (hE' i.1 i.2)).2
      exact Classical.choice (Clause.Variant.renaming
        ⟨⟨Term.var, by rw [Clause.subst_var]; exact hp⟩,
          ⟨Term.var, by rw [Clause.subst_var]; exact hp.symm⟩⟩)
    let C := Execution.Correspondence.ofRenaming hR A .closed
    have hcap := accepted_capped hk hF (C.accepted_toFun (onInstances δ) hacc)
    rw [← hres]
    exact hcap.of_variant (C.resolvent_toFun (onInstances δ) hacc)

/-- **Every class of the execution under closure of a programme of capped clauses has a capped
residual**, for `k ≤ 2`: `[ ]` or a balanced flow of rank at most `k`. -/
theorem execution_cappedClause [DecidableEq Symbol] {k : Nat} (hk : k ≤ 2)
    {P : ι → Clause Symbol} {A : Symbol → Prop} (hP : ∀ i, CappedClause k (P i))
    (κ : Execution P A .closed) : CappedClause k (Execution.resolvent P A .closed κ) :=
  accepted_cappedClause hk (fun i _ => hP i) (Execution.rep_accepted P A .closed κ)

end ResourceInteraction
end TranscendentalSyntax
