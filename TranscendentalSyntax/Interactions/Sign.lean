/-!
# Signs

The sign of a literal, `pos` or `neg`, and the opposite sign. This module imports nothing, so a
theory that needs signs and nothing else of literals does not depend on the term language.
-/

namespace TranscendentalSyntax

/-- The sign of a literal. -/
inductive Sign where
  | pos
  | neg
  deriving DecidableEq, Repr

namespace Sign

/-- The opposite sign. -/
def flip : Sign → Sign
  | pos => neg
  | neg => pos

@[simp] theorem flip_flip (s : Sign) : s.flip.flip = s := by
  cases s <;> rfl

theorem flip_ne (s : Sign) : s.flip ≠ s := by
  cases s <;> decide

/-- Two signs differ exactly when one is the other's flip. -/
theorem ne_iff_eq_flip {s s' : Sign} : s ≠ s' ↔ s' = s.flip := by
  cases s <;> cases s' <;> decide

end Sign

end TranscendentalSyntax
