import TranscendentalSyntax.Execution.ResourceInteraction
import TranscendentalSyntax.Interactions.Invariance

/-!
# Residual occurrences of a directed flow interaction

The classification uses the existing unlinked list and resolventWith.
Closure on selected symbols is separate from graph closure (a cycle).
-/

namespace TranscendentalSyntax
namespace ResourceInteraction

universe u v
variable {ι : Type u} {Symbol : Type v}
variable {F : ι → Flow Symbol} {δ : Interaction ι} {A : Symbol → Prop}

theorem neg_item {n : Nat} {i : ι} (h : δ.instances[n]? = some i) :
    δ.item (programme F) (neg n) = some (.literal ⟨.neg,(F i).input,(F i).left⟩) := by
  simp [Interaction.item,neg,h,programme,Flow.clause]

theorem pos_item {n : Nat} {i : ι} (h : δ.instances[n]? = some i) :
    δ.item (programme F) (pos n) = some (.literal ⟨.pos,(F i).output,(F i).right⟩) := by
  simp [Interaction.item,pos,h,programme,Flow.clause]

theorem neg_occurs (n : Nat) (hn : n < δ.instances.length) :
    neg n ∈ δ.occurrences (programme F) := by
  apply Interaction.mem_occurrences.mpr
  exact ⟨δ.instances[n],List.getElem?_eq_getElem hn,by simp [neg,programme,Flow.clause]⟩

theorem pos_occurs (n : Nat) (hn : n < δ.instances.length) :
    pos n ∈ δ.occurrences (programme F) := by
  apply Interaction.mem_occurrences.mpr
  exact ⟨δ.instances[n],List.getElem?_eq_getElem hn,by simp [pos,programme,Flow.clause]⟩

theorem occurrence_shape {o : Occurrence}
    (h : o ∈ δ.occurrences (programme F)) : o = neg o.inst ∨ o = pos o.inst := by
  obtain ⟨i,_,hk⟩ := Interaction.mem_occurrences.mp h
  have hh : o.pos < 2 := by simpa [programme,Flow.clause] using hk
  rcases o with ⟨n,k⟩
  change k < 2 at hh
  have he : k = 0 ∨ k = 1 := by omega
  rcases he with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem neg_linked_iff (h : δ.Admissible (programme F) A) (n : Nat) :
    neg n ∈ δ.endpoints ↔ ∃ v, Edge δ v n := by
  constructor
  · intro hn
    obtain ⟨l,hl,he⟩ := Interaction.mem_endpoints.mp hn
    obtain hs | hs := link_shape h hl
    · rcases he with he | he
      · have hp := congrArg Occurrence.pos (he.trans hs.1)
        simp [neg,pos] at hp
      · have hi := congrArg Occurrence.inst he
        refine ⟨l.1.inst,Or.inl ?_⟩
        rw [← hs.1,← hi,← hs.2]
        exact hl
    · rcases he with he | he
      · have hi := congrArg Occurrence.inst he
        refine ⟨l.2.inst,Or.inr ?_⟩
        rw [← hs.2,← hi,← hs.1]
        exact hl
      · have hp := congrArg Occurrence.pos (he.trans hs.2)
        simp [neg,pos] at hp
  · rintro ⟨v,hv⟩
    exact Interaction.Linked.right_mem_endpoints hv

theorem pos_linked_iff (h : δ.Admissible (programme F) A) (n : Nat) :
    pos n ∈ δ.endpoints ↔ ∃ v, Edge δ n v := by
  constructor
  · intro hn
    obtain ⟨l,hl,he⟩ := Interaction.mem_endpoints.mp hn
    obtain hs | hs := link_shape h hl
    · rcases he with he | he
      · have hi := congrArg Occurrence.inst he
        refine ⟨l.2.inst,Or.inl ?_⟩
        rw [← hs.2,← hi,← hs.1]
        exact hl
      · have hp := congrArg Occurrence.pos (he.trans hs.2)
        simp [neg,pos] at hp
    · rcases he with he | he
      · have hp := congrArg Occurrence.pos (he.trans hs.1)
        simp [neg,pos] at hp
      · have hi := congrArg Occurrence.inst he
        refine ⟨l.1.inst,Or.inr ?_⟩
        rw [← hs.1,← hi,← hs.2]
        exact hl
  · rintro ⟨v,hv⟩
    exact Interaction.Linked.left_mem_endpoints hv

/-- A cycle leaves no occurrence unlinked. -/
theorem cycle_unlinked {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) (hc : Edge δ (x d) (x 0)) :
    δ.unlinked (programme F) = [] := by
  cases he : δ.unlinked (programme F) with
  | nil => rfl
  | cons o os =>
    have hu : o ∈ δ.unlinked (programme F) := by rw [he]; simp
    obtain ⟨ho,hn⟩ := Interaction.mem_unlinked.mp hu
    obtain ⟨i,hi,hx⟩ := h.2.1 o.inst (Interaction.inst_lt_of_mem_occurrences ho)
    rcases occurrence_shape ho with hneg | hpos
    · apply False.elim
      apply hn
      rw [hneg,← hx,neg_linked_iff ha]
      by_cases hz : i = 0
      · subst i
        exact ⟨x d,hc⟩
      · refine ⟨x (i-1),?_⟩
        have hh := h.1.2.2 (i-1) (by omega)
        rwa [show i-1+1 = i by omega] at hh
    · apply False.elim
      apply hn
      rw [hpos,← hx,pos_linked_iff ha]
      by_cases hz : i = d
      · subst i
        exact ⟨x 0,hc⟩
      · exact ⟨x (i+1),h.1.2.2 i (by omega)⟩

/-- In the open case the only unlinked occurrences are the start's
negative literal and the end's positive literal. -/
theorem path_unlinked {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) (hc : ¬ Edge δ (x d) (x 0))
    (o : Occurrence) :
    o ∈ δ.unlinked (programme F) ↔ o = neg (x 0) ∨ o = pos (x d) := by
  constructor
  · intro hu
    obtain ⟨ho,hn⟩ := Interaction.mem_unlinked.mp hu
    obtain ⟨i,hi,hx⟩ := h.2.1 o.inst (Interaction.inst_lt_of_mem_occurrences ho)
    rcases occurrence_shape ho with hneg | hpos
    · left
      rw [hneg,← hx]
      have hz : i = 0 := by
        by_cases he : i = 0
        · exact he
        · apply False.elim
          apply hn
          rw [hneg,← hx,neg_linked_iff ha]
          refine ⟨x (i-1),?_⟩
          have hh := h.1.2.2 (i-1) (by omega)
          rwa [show i-1+1 = i by omega] at hh
      rw [hz]
    · right
      rw [hpos,← hx]
      have hz : i = d := by
        by_cases he : i = d
        · exact he
        · apply False.elim
          apply hn
          rw [hpos,← hx,pos_linked_iff ha]
          exact ⟨x (i+1),h.1.2.2 i (by omega)⟩
      rw [hz]
  · rintro (rfl | rfl)
    · apply Interaction.mem_unlinked.mpr
      refine ⟨neg_occurs _ (h.1.1 0 (Nat.zero_le _)),?_⟩
      intro hn
      obtain ⟨v,hv⟩ := (neg_linked_iff ha _).mp hn
      rw [start_incoming h ha hv] at hv
      exact hc hv
    · apply Interaction.mem_unlinked.mpr
      refine ⟨pos_occurs _ (h.1.1 d (Nat.le_refl _)),?_⟩
      intro hn
      obtain ⟨v,hv⟩ := (pos_linked_iff ha _).mp hn
      rw [end_outgoing h ha hv] at hv
      exact hc hv

theorem cycle_resolventWith {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) (hc : Edge δ (x d) (x 0))
    (μ : Nat → Term Symbol) : δ.resolventWith (programme F) μ = [] := by
  simp [Interaction.resolventWith,cycle_unlinked h ha hc]

/-- Accepted closed interactions have no selected unlinked literal. -/
theorem unlinked_unselected (h : δ.Accepted (programme F) A .closed)
    {o : Occurrence} {a : Literal Symbol}
    (ho : o ∈ δ.unlinked (programme F)) (hl : δ.literal (programme F) o = some a) :
    ¬ A a.symbol := by
  intro hs
  exact (Interaction.mem_unlinked.mp ho).2 (h.complete o a hl hs)

end ResourceInteraction
end TranscendentalSyntax
