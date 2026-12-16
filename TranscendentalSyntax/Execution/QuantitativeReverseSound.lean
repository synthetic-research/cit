import TranscendentalSyntax.Execution.QuantitativeReverse
import TranscendentalSyntax.Execution.QuantitativeCycleLabels
import TranscendentalSyntax.Interactions.Transfer

/-!
# Soundness of cyclic reverse-probe words

Every non-scalar interaction with the reverse ground probe is a
labelled cyclic word. Its adjacent labels alternate and every
forward label admits the observed ground pair.
-/
namespace TranscendentalSyntax
namespace QuantitativeCycle

open Interaction ResourceInteraction GroundSemantics
universe u v
variable {ι : Type u} {Symbol : Type v}
variable {a b : Symbol} {P : ι → Term Symbol × Term Symbol} {s t : Term Symbol}

def Matches (P : ι → Term Symbol × Term Symbol) (s t : Term Symbol) (i : ι) : Prop :=
  ∃ σ : Nat → Term Symbol, (P i).1.subst σ = s ∧ (P i).2.subst σ = t

def Alternating (w : List (Option ι)) : Prop :=
  ∀ m < w.length,
    (w[m]? = some none ∧ ∃ i, w[(m+1)%w.length]? = some (some i)) ∨
    (w[(m+1)%w.length]? = some none ∧ ∃ i, w[m]? = some (some i))

theorem reverse_cycle_sound (hne : a ≠ b) (hs : GroundTerm s) (ht : GroundTerm t)
    {δ : Interaction (Option ι)}
    (ha : δ.Accepted (ResourceInteraction.programme (reverseFamily a b P s t))
      (probeSelection a b) .closed) :
    ∃ w : List (Option ι), 0 < w.length ∧ w.length = δ.instances.length ∧
      Isomorphic (cycle w) δ ∧ Alternating w ∧
      ∀ (m : Nat) (i : ι), w[m]? = some (some i) → Matches P s t i := by
  obtain ⟨w,hw,⟨e⟩⟩ := labelled_cycle ha (reverse_selected a b P s t)
  have hn : 0 < w.length := hw ▸ List.length_pos_iff.mpr ha.admissible.nonempty
  refine ⟨w,hn,hw,⟨e⟩,?_,?_⟩
  · intro m hm
    let j := (m+1)%w.length
    have hj : j < w.length := Nat.mod_lt _ hn
    let p := w[m]
    let q := w[j]
    have hp : w[m]? = some p := List.getElem?_eq_getElem hm
    have hq : w[j]? = some q := List.getElem?_eq_getElem hj
    have hδp := (e.label m hm).trans hp
    have hδq := (e.label j hj).trans hq
    have hl : (⟨m,0⟩,⟨j,1⟩) ∈ (cycle w).links :=
      List.mem_map.mpr ⟨m,List.mem_range.mpr hm,rfl⟩
    have he : Edge δ (e.toFun j) (e.toFun m) := (e.links_fwd _ hl).symm
    obtain ⟨ρ,hρ⟩ := ha.solvable
    obtain ⟨hport,_⟩ := reverse_edge_data ha.admissible hδq hδp he ρ hρ
    rcases reverse_alternates hne hport with ⟨h₁,i,h₂⟩ | ⟨h₁,i,h₂⟩
    · exact Or.inr ⟨hq.trans (congrArg some h₁),i,hp.trans (congrArg some h₂)⟩
    · exact Or.inl ⟨hp.trans (congrArg some h₁),i,hq.trans (congrArg some h₂)⟩
  · intro m i hi
    have hm := (List.getElem?_eq_some_iff.mp hi).1
    exact reverse_occurrence_match hne hs ht ha ((e.label m hm).trans hi)

theorem fully_selected_resolvent_empty [DecidableEq Symbol]
    {F : ι → Flow Symbol} {δ : Interaction ι} {A : Symbol → Prop}
    (ha : δ.Accepted (ResourceInteraction.programme F) A .closed)
    (hA : ∀ i, A (F i).input ∧ A (F i).output) :
    δ.resolvent (ResourceInteraction.programme F) = [] := by
  have hu : δ.unlinked (ResourceInteraction.programme F) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro o ho
    obtain ⟨⟨z,hz⟩,hn⟩ := Interaction.mem_unlinked_iff.mp ho
    obtain ⟨i,hi,hk⟩ := Interaction.item_eq_some.mp hz
    rcases o with ⟨n,k⟩
    rcases k with _ | _ | k
    · have hl := Interaction.literal_eq_some.mpr (neg_item (F := F) hi)
      exact hn (ha.complete _ _ hl (hA i).1)
    · have hl := Interaction.literal_eq_some.mpr (pos_item (F := F) hi)
      exact hn (ha.complete _ _ hl (hA i).2)
    · simp [ResourceInteraction.programme,Flow.clause] at hk
  simp only [Interaction.resolvent,Interaction.resolventWith,hu,List.filterMap_nil]

end QuantitativeCycle
end TranscendentalSyntax
