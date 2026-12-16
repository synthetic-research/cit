import TranscendentalSyntax.Staging.Staging
import TranscendentalSyntax.Examples.Staging.Competition
import TranscendentalSyntax.Execution.Reindexing
import TranscendentalSyntax.Audit.Consumption
import TranscendentalSyntax.Audit.Sharing
import TranscendentalSyntax.Audit.Staging
import TranscendentalSyntax.Audit.Statements
import TranscendentalSyntax.Audit.Witnesses
import TranscendentalSyntax.Sources.Correspondence
import TranscendentalSyntax.Sources.ES2022

/-!
# Competition: failures of ES2022's Theorem 5.20 and the thesis's §69.43 on counts

The witness is the triple `𝒜′ = ([+c] ⊎ [−c], [+c] ⊎ [−c], ∅)` of `Examples/Staging/Competition.lean`
(EXM), read as ES2022's constellations, with nullary colours and every colour selected. The paper
writes its first constellation `[−c] ⊎ [+c]`; it is the same constellation.

* **Theorem 5.20** (p. 50) fails on counts (`not_theorem520_counts`, F10). The right bracketing
  `Ex(Φ₁ ⊎ Ex(Φ₂ ⊎ ∅))` executes `[+c] ⊎ [−c]` first, to one star `[]`, and then has two
  classes. The left bracketing `Ex(Ex(Φ₁ ⊎ Φ₂) ⊎ ∅)` executes the union `[+c] ⊎ [−c] ⊎ [+c] ⊎ [−c]`
  first, which has four classes, one for each pairing of a `+c` with a `−c`, and then has four
  classes (`Examples.Competition.OnCounts.bracketings_differ`).
* **The thesis's §69.43** (p. 330) fails on counts with the same triple (`not_theorem6943_counts`).
  Its third party is empty, so the three share no ray (`separated_empty`,
  `noSharedRays₃_of_separated`): this is the case on which the paper's Remark `rem:inert` rests.

The witness has no variable, so it meets ES2022's premise on shared variables
(`noSharedVariables₃_of_ground`). Each statement is refuted for the selections closed under `op`,
hence as printed.
-/

namespace TranscendentalSyntax

namespace ES2022

namespace Competition

open Examples Examples.Competition.OnCounts Consumption
open TranscendentalSyntax.Execution (Correspondence rep)

/-! ## The executions -/

/-- `[+c] ⊎ [−c] ⊎ ∅` is `[+c] + [−c]`. -/
def pairEmpty : Correspondence (programme (union Φpair empty)) Pair.P all .maximal :=
  Correspondence.reindex (Sum.elim id Empty.elim) Sum.inl
    (fun | .inl .x => rfl | .inl .y => rfl | .inr e => e.elim)
    (fun i => by cases i <;> rfl)
    (fun | .inl .x => rfl | .inl .y => rfl | .inr e => e.elim)
    all .maximal

/-- `([+c] ⊎ [−c]) ⊎ ([+c] ⊎ [−c])` is the union `[−c] + [+c] + [+c] + [−c]` of
`Examples/Staging/Competition`. -/
def pairPair : Correspondence (programme (union Φpair Φpair)) Union.P all .maximal :=
  Correspondence.reindex
    (fun | .inl .x => .p₁ | .inl .y => .n₁ | .inr .x => .p₂ | .inr .y => .n₂)
    (fun | .p₁ => .inl .x | .n₁ => .inl .y | .p₂ => .inr .x | .n₂ => .inr .y)
    (fun | .inl .x => rfl | .inl .y => rfl | .inr .x => rfl | .inr .y => rfl)
    (fun i => by cases i <;> rfl)
    (fun | .inl .x => rfl | .inl .y => rfl | .inr .x => rfl | .inr .y => rfl)
    all .maximal

/-- The right bracketing of `𝒜′`, `Φ₁ ⊎ Ex(Φ₂ ⊎ ∅)`. -/
noncomputable def right :
    Correspondence (programme (union Φpair (ex (union Φpair empty) allColours)))
      (Staging.staged Pair.P Pair.P (rep Pair.P all .maximal)) all .maximal :=
  (unionExCorrespondence allColours_opClosed rfl programme_Φpair hS all .maximal).trans
    (stagedCorrespondence pairEmpty Pair.P all .maximal)

/-- The left bracketing of `𝒜′`, `Ex(Φ₁ ⊎ Φ₂) ⊎ ∅`. -/
noncomputable def left :
    Correspondence (programme (union (ex (union Φpair Φpair) allColours) empty))
      (Staging.staged Empty.elim Union.P (rep Union.P all .maximal)) all .maximal :=
  (exUnionCorrespondence allColours_opClosed rfl programme_empty hS all .maximal).trans
    (stagedCorrespondence pairPair Empty.elim all .maximal)

/-! ## Premises -/

theorem ground_triple (C : Colour Sym → Prop) : NoSharedVariables₃ Φpair Φpair empty C :=
  noSharedVariables₃_of_ground (ground_Φpair.union (ground_Φpair.union fun e => e.elim)) C

/-- In `𝒜′`, the third party is empty: it links nothing. -/
theorem separated_empty (C : Colour Sym → Prop) :
    Separated (union Φpair (union Φpair empty)) C (Third 2) :=
  fun _ _ _ _ _ => ⟨fun ⟨e, _⟩ => e.elim, fun ⟨e, _⟩ => e.elim⟩

/-! ## Theorem 5.20 and §69.43 -/

/-- **ES2022's Theorem 5.20 fails on counts with the triple `𝒜′`** (F10), for selections closed
under `op`. -/
theorem not_theorem520_counts : ¬ Theorem520.{0, 0} Sym .opClosed .counts := fun h =>
  not_same_counts_of_correspondences allColours_opClosed hS right left
    (fun h' => bracketings_differ h'.symm)
    (h Pair.Idx Pair.Idx Empty Φpair Φpair empty allColours allColours_opClosed (ground_triple _))

/-- **The thesis's §69.43 fails on counts with the triple `𝒜′`**, whose third party is empty. -/
theorem not_theorem6943_counts : ¬ Theorem6943.{0, 0} Sym .opClosed .counts := fun h =>
  not_same_counts_of_correspondences allColours_opClosed hS right left
    (fun h' => bracketings_differ h'.symm)
    (h Pair.Idx Pair.Idx Empty Φpair Φpair empty allColours allColours_opClosed
      (noSharedRays₃_of_separated 2 (separated_empty _)))

end Competition

end ES2022

end TranscendentalSyntax
