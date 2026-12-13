import TranscendentalSyntax.Execution.QuantitativeWordRotation
import TranscendentalSyntax.Execution.QuantitativeReverseComplete
import TranscendentalSyntax.Execution.Invariance

/-!
# Forward-word presentation of actual reverse-probe classes

Every matching index is kept as an index of the original family.
The map from words to actual execution classes is onto, with
exactly the rotation relation in each positive length.
-/
namespace TranscendentalSyntax
namespace QuantitativeCycle

open Interaction ResourceInteraction GroundSemantics
universe u v
variable {ι : Type u} {Symbol : Type v}
variable {a b : Symbol} {P : ι → Term Symbol × Term Symbol} {s t : Term Symbol}

abbrev Matching (P : ι → Term Symbol × Term Symbol) (s t : Term Symbol) :=
  {i : ι // Matches P s t i}

theorem matching_word_accepted (a b : Symbol) (hs : GroundTerm s) (ht : GroundTerm t)
    {n : Nat} (hn : 0<n) (f : Fin n → Matching P s t) :
    (cycle (word (fun j => (f j).val))).Accepted
      (ResourceInteraction.programme (reverseFamily a b P s t)) (probeSelection a b) .closed := by
  apply reverse_cycle_complete a b P s t hs ht _ (by simp; omega) (word_alternating _)
  intro m i hi
  have hm := (List.getElem?_eq_some_iff.mp hi).1
  rw [word_length] at hm
  let j : Fin n := ⟨m/2,by omega⟩
  by_cases h : m%2=0
  · have he : m=2*j.val := by dsimp [j]; omega
    rw [he,word_even] at hi
    have he' := Option.some.inj (Option.some.inj hi)
    rw [← he']
    exact (f j).property
  · have he : m=2*j.val+1 := by dsimp [j]; omega
    rw [he,word_odd] at hi
    cases hi

theorem matching_word_exists (hne : a ≠ b) (hs : GroundTerm s) (ht : GroundTerm t)
    {δ : Interaction (Option ι)}
    (ha : δ.Accepted (ResourceInteraction.programme (reverseFamily a b P s t))
      (probeSelection a b) .closed) :
    ∃ (n : Nat) (_hn : 0<n) (f : Fin n → Matching P s t),
      δ.instances.length=2*n ∧ Isomorphic (cycle (word (fun j => (f j).val))) δ := by
  obtain ⟨w,hw,hlen,he,hAlt,hm⟩ := reverse_cycle_sound hne hs ht ha
  obtain ⟨n,f,k,hn,hn',_,hr⟩ := forward_normalization w hw hAlt
  have hf : ∀ j : Fin n, Matches P s t (f j) := by
    intro j
    have h := hr (2*j.val) (by rw [word_length]; omega)
    rw [word_even] at h
    exact hm _ _ h
  refine ⟨n,hn',fun j => ⟨f j,hf j⟩,by omega,?_⟩
  exact (show Isomorphic (cycle (word f)) (cycle w) from
    ⟨liftRotation (by rw [word_length,hn]) k hr⟩).trans he

def wordClass (a b : Symbol) (hs : GroundTerm s) (ht : GroundTerm t)
    {n : Nat} (hn : 0<n) (f : Fin n → Matching P s t) :
    Execution (ResourceInteraction.programme (reverseFamily a b P s t))
      (probeSelection a b) .closed :=
  Execution.mk _ _ _ _ (matching_word_accepted a b hs ht hn f)

theorem wordClass_eq_iff (a b : Symbol) (hs : GroundTerm s) (ht : GroundTerm t)
    {n : Nat} (hn : 0<n) (f g : Fin n → Matching P s t) :
    wordClass a b hs ht hn f = wordClass a b hs ht hn g ↔
      ∃ k : Fin n, ∀ j : Fin n, g (j+k)=f j := by
  rw [wordClass,wordClass,Execution.mk_eq_mk_iff,word_iso_iff _ _ hn]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,fun j => Subtype.ext (h j)⟩
  · rintro ⟨k,h⟩
    exact ⟨k,fun j => congrArg Subtype.val (h j)⟩

end QuantitativeCycle
end TranscendentalSyntax
