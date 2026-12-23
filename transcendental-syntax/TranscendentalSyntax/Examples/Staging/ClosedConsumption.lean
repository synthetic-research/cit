import TranscendentalSyntax.Examples.Staging.ClosedCompetition
import TranscendentalSyntax.Examples.Staging.Consumption
import TranscendentalSyntax.Staging.Conditions

/-!
# Consumption under closure becomes competition

The consumption example of `Examples/Staging/Consumption.lean` (`Examples.Consumed`), computed there under
structural maximality on all symbols, computed again under closure. `Ψ = [+c] + [−c]` executes
first and `Ψ' = [−c]` is kept. Both stages select the symbol `c` alone (`Examples.onlyC`): in the
notation of `Staging/Counting.lean`, where the first stage selects `A` and the second
`C ⊇ A`, here `A = C = {c}`.

* **The first stage.** Every literal of `Ψ` is on `c` and has a partner in `Ψ`, so closure on `c`
  accepts the same interactions as structural maximality on all symbols
  (`Examples.maximal_iff_closed`, `Competition.OnCounts.pair_onC`): one class, `[+c]` linked to
  `[−c]`, with resolvent `[]`.
* **The direct programme** `[−c] + [+c] + [−c]` is `Three` up to the order of its clauses
  (`Consumed.directClosed`). Its literals are on `c` and have partners (`Consumed.three_onC`), so
  it has two classes, `[+c]` linked to either `[−c]`, both with resolvent `[]`
  (`Consumed.closedDirectListing`).
* **The staged programme** corresponds to `[−c] + []` (`Consumed.stagedClosed`). It has one class,
  `[]` alone (`Consumed.closedListing`, `Consumed.closedStagedListing`). `[−c]` alone is not
  complete: its literal is on `c` and unlinked (`Consumed.closed_not_complete_lone`).
* **So the direct and the staged execution have the same resolvents**, `{[]}`
  (`Consumed.closed_sameResolvents`), **and not the same counts**: two classes against one
  (`Consumed.closed_not_sameCounts`).

**Consumption becomes competition.** Under structural maximality the staged execution gains the
resolvent `[−c]`, so the two executions differ on sets (`Consumed.not_sameResolvents`): executing
`Ψ` first consumes the partner of the `−c` of `Ψ'`, which then has no partner in the staged
programme, so structural maximality stops requiring it. Closure requires it whatever the programme,
so `[−c]` alone is never a class, and only the counts change. In the direct programme the `+c` can
link to either `−c`; executing `Ψ` first commits it to the `−c` of `Ψ`. That is competition, as in
`Examples/Staging/ClosedCompetition.lean`.

Under closure, staging never adds a resolvent (`Staging.exists_variant_direct_closed`). The
symbol `c` is not private to the first stage, since `Ψ'` has a literal on `c`
(`Consumed.not_private`), so `Staging.sameResolvents_closed` and the counts of
`Staging/Counting.lean` do not apply; here the resolvents agree and the counts do not.

Sources. The paper's Example 3.5(1) (`ex:eligibility`, consumption): "`Ψ = [+c] ⊎ [−c]` and
`Ψ' = [−c]`. […] `Ex(Ψ) = [ ]`, so `S = {[ ], [−c]}`, while `U = {[ ]}`, from two classes", where
the paper's saturation is structural maximality. The design note, `docs/reconstruction.md`, §4.2,
item 1: structural maximality's requirement shrinks when a required literal's "partners are linked
in the first stage (consumption)", and "Competition, where each occurrence is used once, belongs to
interaction itself and remains under closure." The computation under closure is the second hand
computation of item C1 of the scope audit (`docs/scope-audit.md`). The paper's nullary colours are
literals here, whose argument is the constant `nil`.
-/

namespace TranscendentalSyntax

namespace Examples

open Interaction Execution

namespace Consumed

/-- Every literal of `[+c] + [−c] + [−c]` is on `c` and complementary to a literal of it. -/
theorem three_onC : OnC Three.P :=
  onC_of_list [.x, .y₁, .y₂] (fun i => by cases i <;> decide) (by decide)

/-- `c` is not private to the first stage: `Ψ' = [−c]` has a literal on `c`. -/
theorem not_private : ¬ Staging.Private (fun _ : Unit => [neg .c]) onlyC :=
  fun h => h () 0 (lit .neg .c) rfl rfl

/-- The direct programme, `[−c]` next to `[+c] + [−c]`, is `Three` up to the order of its clauses,
under closure on `c`. -/
def directClosed :
    Correspondence (Staging.direct (fun _ : Unit => [neg .c]) Pair.P) Three.P onlyC .closed :=
  Correspondence.reindex
    (fun | .inl () => .y₁ | .inr .x => .x | .inr .y => .y₂)
    (fun | .y₁ => .inl () | .x => .inr .x | .y₂ => .inr .y)
    (fun i => by
      cases i with
      | inl u => rfl
      | inr i => cases i <;> rfl)
    (fun i => by cases i <;> rfl)
    (fun i => by
      cases i with
      | inl u => rfl
      | inr i => cases i <;> rfl)
    onlyC .closed

/-- **Two classes under closure** for the direct programme, `[+c]` linked to either `[−c]`, both
with resolvent `[]`, as for `Three` under structural maximality. -/
def closedDirectListing :
    Listing (Staging.direct (fun _ : Unit => [neg .c]) Pair.P) onlyC .closed Three.Cls :=
  (Three.listing.change (maximal_iff_closed three_onC)).transfer directClosed

/-- The staged programme, `[−c]` next to the execution of `[+c] + [−c]` closed on `c`, corresponds
to `Q = [−c] + []` under closure on `c`. -/
noncomputable def stagedClosed :
    Correspondence (Staging.staged (fun _ : Unit => [neg .c]) Pair.P (rep Pair.P onlyC .closed))
      Q onlyC .closed :=
  (Pair.listing.change (maximal_iff_closed Competition.OnCounts.pair_onC)).stagedCorrespondence
    (fun _ => [neg .c]) (fun _ => [])
    (fun _ => by
      show Clause.Variant ((pair Pair.Idx.x Pair.Idx.y 0 0).resolvent Pair.P) []
      rw [Pair.resolvent]
      exact Clause.Variant.refl _)
    onlyC .closed

/-- **`[−c]` alone is not complete under closure**: its literal is on `c` and unlinked. Under
structural maximality it is a class (`listing`), since its literal has no partner in `Q`. -/
theorem closed_not_complete_lone :
    ¬ (single (Sum.inl () : Unit ⊕ Unit)).Complete Q onlyC .closed :=
  fun h => single_complete_iff.1 h 0 (lit .neg .c) rfl rfl

/-- **One class under closure**, `[]` alone. -/
def closedListing : Listing Q onlyC .closed Unit where
  classes _ := single (.inr ())
  accepted _ := single_accepted fun _ _ hk _ => by simp [Q] at hk
  distinct _ _ _ := rfl
  exhaustive δ h := by
    rcases h.admissible.single_or_pair (fun _ => 0) (requiredAt_of_no_partner _ noPartner) with
      ⟨i, rfl⟩ | ⟨i, j, a, b, -, ha, hb, -, hab⟩
    · rcases i with ⟨⟩ | ⟨⟩
      · exact absurd h.complete closed_not_complete_lone
      · exact ⟨(), ⟨Iso.refl _⟩⟩
    · exact absurd ⟨j, _, b, hb, hab⟩ (noPartner _ _ _ ha)

/-- On sets, under closure, `Q` is `{[]}`. -/
theorem closed_resolventsAre : ResolventsAre Q onlyC .closed [[]] :=
  closedListing.resolventsAre [[]]
    (fun _ => ⟨[], List.mem_singleton_self _, by
      show Clause.Variant ((single (Sum.inr () : Unit ⊕ Unit)).resolvent Q) []
      rw [Consumed.resolvent]
      exact Clause.Variant.refl _⟩)
    (fun r hr => ⟨(), by
      rw [List.mem_singleton] at hr
      subst hr
      show Clause.Variant ((single (Sum.inr () : Unit ⊕ Unit)).resolvent Q) []
      rw [Consumed.resolvent]
      exact Clause.Variant.refl _⟩)

/-- **One class under closure** for the staged programme, `[]` alone. -/
noncomputable def closedStagedListing :
    Listing (Staging.staged (fun _ : Unit => [neg .c]) Pair.P (rep Pair.P onlyC .closed)) onlyC
      .closed Unit :=
  closedListing.transfer stagedClosed

/-- **The same resolvents under closure**: both executions have the resolvents `{[]}`. -/
theorem closed_sameResolvents :
    SameResolvents
      (Staging.staged (fun _ : Unit => [neg .c]) Pair.P (rep Pair.P onlyC .closed)) onlyC .closed
      (Staging.direct (fun _ : Unit => [neg .c]) Pair.P) onlyC .closed :=
  ResolventsAre.sameResolvents (stagedClosed.resolventsAre closed_resolventsAre)
    (directClosed.resolventsAre (Three.resolventsAre.change (maximal_iff_closed three_onC)))

/-- **Not the same counts under closure**: one class against two. -/
theorem closed_not_sameCounts :
    ¬ SameCounts
      (Staging.staged (fun _ : Unit => [neg .c]) Pair.P (rep Pair.P onlyC .closed)) onlyC .closed
      (Staging.direct (fun _ : Unit => [neg .c]) Pair.P) onlyC .closed := fun h =>
  closedDirectListing.not_sameCounts closedStagedListing
    (fun g hg => absurd (hg (a₁ := .one) (a₂ := .two) rfl) (by decide)) h.symm

end Consumed

end Examples

end TranscendentalSyntax
