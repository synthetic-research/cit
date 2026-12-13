import TranscendentalSyntax.Examples.Loop
import TranscendentalSyntax.Examples.Cycles
import TranscendentalSyntax.Execution.ResourceInteraction
import TranscendentalSyntax.Execution.ResourceResidual
import TranscendentalSyntax.Execution.Reindexing

/-!
# Indexed cycles and rotation stabilizers

A cyclic interaction remembers source indices, not merely clause
variants. Isomorphisms preserve item positions. Forgetting labels
gives the already verified uncoloured cycle; restoring labels
restricts its rotations to the stabilizer of the indexed word.
-/
namespace TranscendentalSyntax
namespace QuantitativeCycle

open Interaction
universe u v
variable {ι : Type u} {Symbol : Type v}

def cycle (w : List ι) : Interaction ι :=
  ⟨w,(Examples.Loop.cycle w.length).links⟩

@[simp] theorem cycle_length (w : List ι) : (cycle w).instances.length = w.length := rfl

def preserves (w z : List ι) (k : Nat) : Prop :=
  ∀ m < w.length, z[(m+k)%w.length]? = w[m]?

def forgetIso {w z : List ι} (h : w.length = z.length)
    (e : Iso (cycle w) (cycle z)) :
    Iso (Examples.Loop.cycle w.length) (Examples.Loop.cycle w.length) where
  toFun := e.toFun
  invFun := e.invFun
  toFun_lt m hm := by
    rw [Examples.Loop.cycle_length] at hm ⊢
    exact h.symm ▸ e.toFun_lt m hm
  invFun_lt m hm := by
    rw [Examples.Loop.cycle_length] at hm ⊢
    exact e.invFun_lt m (h ▸ hm)
  left_inv m hm := e.left_inv m (by simpa using hm)
  right_inv m hm := e.right_inv m (by simpa [← h] using hm)
  label m hm := by
    have hm' : m < w.length := by simpa using hm
    have ht := e.toFun_lt m hm'
    have ht' : e.toFun m < w.length := h.symm ▸ ht
    simp [Examples.Loop.cycle,hm',ht']
  links_fwd l hl := by
    have he := e.links_fwd l hl
    change (Examples.Loop.cycle z.length).Linked _ _ at he
    rwa [← h] at he
  links_bwd l hl := by
    have hl' : l ∈ (cycle z).links := by
      change l ∈ (Examples.Loop.cycle z.length).links
      rwa [← h]
    exact e.links_bwd l hl'

theorem iso_rotation {w z : List ι} (h : w.length = z.length)
    (e : Iso (cycle w) (cycle z)) :
    ∀ m < w.length, e.toFun m = (m+e.toFun 0)%w.length := by
  intro m hm
  exact Examples.Loop.eq_rotation (forgetIso h e) m hm

def liftRotation {w z : List ι} (h : w.length = z.length) (k : Nat)
    (hk : preserves w z k) : Iso (cycle w) (cycle z) := by
  let e := Examples.Loop.rotation w.length k
  have hlen : (cycle w).instances.length = (Examples.Loop.cycle w.length).instances.length := by simp
  have hlen' : (cycle z).instances.length = (Examples.Loop.cycle w.length).instances.length := by simp [h]
  refine {
    toFun := e.toFun
    invFun := e.invFun
    toFun_lt := fun m hm => by rw [hlen']; exact e.toFun_lt m (hlen ▸ hm)
    invFun_lt := fun m hm => by rw [hlen]; exact e.invFun_lt m (hlen' ▸ hm)
    left_inv := fun m hm => e.left_inv m (hlen ▸ hm)
    right_inv := fun m hm => e.right_inv m (hlen' ▸ hm)
    label := fun m hm => hk m hm
    links_fwd := ?_
    links_bwd := ?_ }
  · intro l hl
    have he := e.links_fwd l hl
    change (Examples.Loop.cycle z.length).Linked _ _
    rwa [← h]
  · intro l hl
    change l ∈ (Examples.Loop.cycle z.length).links at hl
    rw [← h] at hl
    exact e.links_bwd l hl

theorem isomorphic_iff_rotation (w z : List ι) (h : w.length = z.length)
    (hn : 0 < w.length) :
    Isomorphic (cycle w) (cycle z) ↔ ∃ k < w.length, preserves w z k := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.toFun 0,?_,?_⟩
    · have he := e.toFun_lt 0 hn
      exact h.symm ▸ he
    · intro m hm
      have he := e.label m hm
      rw [iso_rotation h e m hm] at he
      exact he
  · rintro ⟨k,_,hk⟩
    exact ⟨liftRotation h k hk⟩

/-- Every genuine automorphism is uniquely determined on existing
instances by its label-preserving rotation. No count of the arbitrary
values of the Nat maps outside the instance range is intended. -/
theorem automorphism_rotation (w : List ι) (hn : 0 < w.length)
    (e : Iso (cycle w) (cycle w)) :
    ∃ k < w.length, preserves w w k ∧
      (∀ m < w.length, e.toFun m = (m+k)%w.length) ∧
      (∀ j < w.length, (∀ m < w.length, e.toFun m = (m+j)%w.length) → j = k) := by
  have hk : e.toFun 0 < w.length := e.toFun_lt 0 hn
  refine ⟨e.toFun 0,hk,?_,iso_rotation rfl e,?_⟩
  · intro m hm
    have he := e.label m hm
    rw [iso_rotation rfl e m hm] at he
    exact he
  · intro j hj h
    have he := h 0 hn
    simpa only [Nat.zero_add,Nat.mod_eq_of_lt hj] using he.symm

/-- A fully selected two-literal interaction has an unlabelled
cycle shape, even if the source indices are all different. -/
theorem unlabelled_cycle {F : ι → ResourceInteraction.Flow Symbol}
    {δ : Interaction ι} {A : Symbol → Prop}
    (ha : δ.Accepted (ResourceInteraction.programme F) A .closed)
    (hA : ∀ i, A (F i).input ∧ A (F i).output) :
    Isomorphic (Examples.Loop.cycle δ.instances.length) (δ.reindex (fun _ => ())) := by
  let γ := δ.reindex (fun _ => ())
  have hlen : γ.instances.length = δ.instances.length := by simp [γ]
  change Isomorphic (Examples.Cycles.cycleAt () δ.instances.length) γ
  rw [← hlen]
  apply Examples.Cycles.isomorphic_cycleAt
  · intro m hm
    have he := List.getElem?_eq_getElem hm
    exact he
  · intro l hl
    have hh := ResourceInteraction.link_shape ha.admissible hl
    rcases hh with h | h
    · right
      exact ⟨congrArg Occurrence.pos h.1,congrArg Occurrence.pos h.2⟩
    · left
      exact ⟨congrArg Occurrence.pos h.1,congrArg Occurrence.pos h.2⟩
  · intro l hl
    rw [hlen]
    exact ha.admissible.inst_lt_of_mem_links hl
  · intro m hm
    rw [hlen] at hm
    have hi := List.getElem?_eq_getElem hm
    have h₀ := Interaction.literal_eq_some.mpr (ResourceInteraction.neg_item (F := F) hi)
    have h₁ := Interaction.literal_eq_some.mpr (ResourceInteraction.pos_item (F := F) hi)
    exact ⟨ha.complete _ _ h₀ (hA _).1,ha.complete _ _ h₁ (hA _).2⟩
  · exact ha.admissible.disjoint
  · intro m hm
    rw [hlen] at hm
    exact (Interaction.reaches_iff_of_links (δ := δ) (δ' := γ) rfl).mp
      (ha.admissible.connected m hm)
  · intro h
    have h' : δ.instances.length = 0 := by rw [← hlen,h]; rfl
    exact ha.admissible.nonempty (List.length_eq_zero_iff.mp h')

end QuantitativeCycle
end TranscendentalSyntax
