import TranscendentalSyntax.Execution.GroundProbeScalars
import TranscendentalSyntax.Execution.GroundCongruence

/-!
# Probe tests as ordinary programme contexts

The Option-indexed tested family is a presentation of the sum with
a one-clause programme. This lemma connects the characteristic
tests to the general contextual congruence without requiring
equality of the two index types.
-/
namespace TranscendentalSyntax
namespace GroundProbe

open GroundSemantics
universe u u' v
variable {ι : Type u} {ι' : Type u'} {Symbol : Type v}
variable {a b : Symbol} {P : ι → Option (Pair Symbol)}

def probeContext (a b : Symbol) (s t m : Term Symbol) : Unit → Clause Symbol :=
  fun _ => probe a b s t m

theorem tested_context_iff [DecidableEq Symbol] (s t m : Term Symbol) (A : Symbol → Prop)
    (D : Clause Symbol) :
    ClassGroundSupport (tested a b P s t m) A D ↔
      ClassGroundSupport (add (family a b P) (probeContext a b s t m)) A D := by
  rw [← symbolic_class_iff,← symbolic_class_iff]
  constructor
  · apply symbolic_support_variant_mono
    intro i
    cases i with
    | none => exact ⟨Sum.inr (),Clause.Variant.refl _⟩
    | some i => exact ⟨Sum.inl i,Clause.Variant.refl _⟩
  · apply symbolic_support_variant_mono
    intro i
    cases i with
    | inl i => exact ⟨some i,Clause.Variant.refl _⟩
    | inr j => exact ⟨none,Clause.Variant.refl _⟩

/-- Full abstraction by a separating family of actual contexts.
The forward direction also implies equality of ground observations
after all arbitrary contexts, by contextual_ground_congruence. -/
theorem contextual_probe_full_abstraction [DecidableEq Symbol] (c : Symbol)
    (hne : a ≠ b) (Q : ι' → Option (Pair Symbol)) :
    GroundEquivalent (family a b P) (family a b Q) ↔
      (ClassGroundSupport (family a b P) (fun _ => False) [] ↔
        ClassGroundSupport (family a b Q) (fun _ => False) []) ∧
      (∀ s t : Term Symbol, GroundTerm s → GroundTerm t →
        (ClassGroundSupport (add (family a b P) (probeContext a b s t (.symbol c)))
          (selected a b) [.term (.symbol c)] ↔
         ClassGroundSupport (add (family a b Q) (probeContext a b s t (.symbol c)))
          (selected a b) [.term (.symbol c)])) := by
  rw [execution_probe_full_abstraction c hne Q]
  constructor
  · rintro ⟨hsc,hpr⟩
    exact ⟨hsc,fun s t hs ht => (tested_context_iff (P := P) s t _ _ _).symm.trans
      ((hpr s t hs ht).trans (tested_context_iff (P := Q) s t _ _ _))⟩
  · rintro ⟨hsc,hpr⟩
    exact ⟨hsc,fun s t hs ht => (tested_context_iff (P := P) s t _ _ _).trans
      ((hpr s t hs ht).trans (tested_context_iff (P := Q) s t _ _ _).symm)⟩

end GroundProbe
end TranscendentalSyntax
