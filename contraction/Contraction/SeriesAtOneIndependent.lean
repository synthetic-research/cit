import Contraction.SeriesAtOneSupport

/-!
# Independent execution at one

Independent execution follows from the certified weighted staging
law and the empty-selection identity. No new interaction-class
enumeration is needed, including when both summands contain equal
plain-only or empty configurations.
-/

namespace Contraction
open TranscendentalSyntax

namespace SeriesAtOne

universe v
variable {Symbol : Type v}

/-- A summand which avoids the cut passes through unchanged. -/
theorem execute_add_avoiding [DecidableEq Symbol]
    (S T : SeriesAtOne Symbol) (A : Symbol → Prop)
    (hT : AvoidsSelection T A) :
    execute (S + T) A = execute S A + T := by
  have h := execute_staging_union S T A (fun _ => False) hT
  have hsel : (fun s => A s ∨ False) = A :=
    funext fun _ => propext (or_false _)
  rw [execute_empty, hsel] at h
  simpa only [add_comm] using h.symm

/-- Avoidance is preserved by every cut: surviving heads originate
in nonzero source support. -/
theorem execute_preserves_avoidance [DecidableEq Symbol]
    (S : SeriesAtOne Symbol) (A B : Symbol → Prop)
    (hS : AvoidsSelection S B) :
    AvoidsSelection (execute S A) B := by
  intro C hC a ha
  exact (execute_signedSupport S A (fun s _ => ¬ B s) hS C hC a ha).1

/-- Two cuts with separated supports may be executed independently.
The cuts themselves need not be disjoint as sets of symbols; the
hypotheses forbid each summand from using the other's cut. -/
theorem execute_independent [DecidableEq Symbol]
    (S T : SeriesAtOne Symbol) (A B : Symbol → Prop)
    (hS : AvoidsSelection S B) (hT : AvoidsSelection T A) :
    execute (S + T) (fun s => A s ∨ B s) =
      execute S A + execute T B := by
  have h := execute_staging_union S T A B hT
  rw [execute_add_avoiding T (execute S A) B
    (execute_preserves_avoidance S A B hS)] at h
  rw [add_comm T S] at h
  exact h.symm.trans (add_comm _ _)

end SeriesAtOne
end Contraction
