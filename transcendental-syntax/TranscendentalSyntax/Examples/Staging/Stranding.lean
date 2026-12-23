import TranscendentalSyntax.Examples.Staging.ClosedCompetition
import TranscendentalSyntax.Examples.Staging.Consumption
import TranscendentalSyntax.Staging.Conditions

/-!
# Stranding: closure's own loss

Staging under closure adds no resolvent (`Staging.exists_variant_direct_closed`), but it can lose
one that structural maximality keeps. `Ψ = [+c]` executes first and `Ψ' = [−c]` is kept.

**Under closure on `c`** in both stages (`Examples.onlyC`):

* The first stage has no class (`Stranding.First.closed_not_accepted`): `+c` is on `c`, so it must
  be linked, and it has no partner in `Ψ`.
* So the staged programme corresponds to `[−c]` alone (`Stranding.ClosedStaged.staged`), which has
  no class either (`Stranding.closed_staged_not_accepted`).
* The direct programme `[−c] + [+c]` is `Examples.Pair` up to the order of its clauses
  (`Stranding.directAt`). It has one class, `[−c]` linked to `[+c]`, with resolvent `[]`
  (`Stranding.closedDirectListing`, `Stranding.closed_direct_oneClass`,
  `Stranding.closed_direct_resolventsAre`).
* So the staged and the direct execution do not have the same resolvents
  (`Stranding.closed_not_sameResolvents`). The symbol `c` is not private to the first stage, since
  `Ψ'` has a literal on `c` (`Stranding.not_private`), so `Staging.sameResolvents_closed` does not
  apply.

**Under structural maximality on all symbols** (`Examples.all`), both executions have exactly one
class, with resolvent `[]`, and they have the same resolvents and the same counts:

* In the first stage `[+c]` alone is accepted (`Stranding.First.maximalListing`): `+c` has no
  complementary literal in `Ψ`, so structural maximality does not require it. Its resolvent is
  `[+c]`, so the staged programme corresponds to the direct one (`Stranding.maximalStaged`).
* The second stage links `[−c]` with `[+c]`: one class, with resolvent `[]`
  (`Stranding.maximal_staged_oneClass`, `Stranding.maximal_staged_resolventsAre`), as in the direct
  execution (`Stranding.maximal_direct_oneClass`, `Stranding.maximal_direct_resolventsAre`).
* So the two executions have the same resolvents and the same counts
  (`Stranding.maximal_sameResolvents`, `Stranding.maximal_sameCounts`).

**The mechanism.** Take a clause of the first part with literals on selected symbols, all of whose
partners lie in the second part. Closure requires those literals to be linked in the first stage,
where they have no partner, so the clause occurs in no class of the first stage, and what it would
have contributed is lost: here `[+c]`, whose only partner is the `−c` of `Ψ'`, and with it the
direct class that links the two. Structural maximality requires only the literals that have a
partner in the part being executed, so it does not require these in the first stage, and the clause
can pass through: here `[+c]` alone is a class of the first stage, and links in the second.

**The mirror of lost eligibility.** Structural maximality recomputes its requirement on the part
being executed; closure does not. In lost eligibility (`Examples/Staging/Eligibility.lean`,
`Examples/Staging/Consumption.lean`, `Examples/Staging/DropOut.lean`), the requirement recomputed on the staged
programme drops literals that the direct programme requires, and the staged execution gains
resolvents under structural maximality, which it never does under closure
(`Staging.exists_variant_direct_closed`). Here the requirement recomputed on the part executed first
drops literals whose partners lie in the second part, which closure keeps requiring, and closure
loses a resolvent that structural maximality keeps.

The example on sets of `Examples/Staging/ClosedCompetition.lean` (`Competition.OnSets`) also loses links
across the parts under closure, mixed with competition. There each clause of `Ψ` has partners in
`Ψ` as well as in `Ψ'`, the first stage links them within `Ψ`, and the staged execution has the
resolvents `[d]` and `[a]` only: the direct classes that link a clause of `Ψ` to one of `Ψ'`, with
resolvents `[]` and `[d, a]`, have no staged counterpart. Here `[+c]` has no partner in `Ψ` at all,
so nothing competes for it, and the loss is isolated.

Sources. The paper studies its mechanisms of loss (Section 3.2, `sec:mechanisms`: competition, lost
eligibility and witness symmetry) under structural maximality; this example is not among them. It
belongs to the account of information loss of the design note, `docs/reconstruction.md`, §4.2,
item 1, where closure's requirement "depends only on symbols and survives staging" and structural
maximality's "is recomputed on resolvents". As the paper reports Maestracci's second staging law
(Section 7.1), the law assumes that no edge of colour in `C` of the dependency graph joins `Φ` and
`Φ'`; here an edge of colour `c` joins `[+c]` and `[−c]`. The paper's nullary colours are literals
here, whose argument is the constant `nil`.
-/

namespace TranscendentalSyntax

namespace Examples

open Interaction Execution

namespace Stranding

/-! ### The first stage: `[+c]` -/

namespace First

/-- `Ψ = [+c]`, executed first. -/
def P : Unit → Clause Sym :=
  fun _ => [pos .c]

theorem ground (i : Unit) (ρ : Nat → Term Sym) : (P i).subst ρ = P i :=
  rfl

/-- `+c` has no partner in `Ψ`. -/
theorem noPartner (i : Unit) (k : Nat) (a : Literal Sym) (hk : (P i)[k]? = some (.literal a)) :
    ¬ HasPartner P a :=
  no_partner [lit .pos .c] (fun i => by cases i; decide) (by decide) hk

/-- **`[+c]` alone is not complete under closure on `c`**: its literal is on `c` and unlinked. -/
theorem closed_not_complete : ¬ (single ()).Complete P onlyC .closed :=
  fun h => single_complete_iff.1 h 0 (lit .pos .c) rfl rfl

/-- **No class under closure on `c`**: `+c` must be linked, and it has no partner in `Ψ`. -/
theorem closed_not_accepted (δ : Interaction Unit) : ¬ δ.Accepted P onlyC .closed := by
  intro h
  rcases h.admissible.single_or_pair (fun _ => 0) (requiredAt_of_no_partner _ noPartner) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, -, ha, hb, -, hab⟩
  · cases i
    exact closed_not_complete h.complete
  · exact noPartner _ _ _ ha ⟨j, _, b, hb, hab⟩

/-- The execution of `[+c]` closed on `c` has no class. -/
def closedListing : Listing P onlyC .closed Empty where
  classes e := e.elim
  accepted e := e.elim
  distinct e := e.elim
  exhaustive δ h := absurd h (closed_not_accepted δ)

/-- **One class under structural maximality**, `[+c]` alone: `+c` has no complementary literal in
`Ψ`, so it is not required. -/
def maximalListing : Listing P all .maximal Unit :=
  lonelyListing noPartner

theorem resolvent : (single ()).resolvent P = [pos .c] := by
  rw [resolvent_eq_of_ground ground]
  rfl

end First

/-- `c` is not private to the first stage: `Ψ' = [−c]` has a literal on `c`. -/
theorem not_private : ¬ Staging.Private (fun _ : Unit => [neg .c]) onlyC :=
  fun h => h () 0 (lit .neg .c) rfl rfl

/-- The direct programme, `[−c]` next to `[+c]`, is `Examples.Pair`, `[+c] + [−c]`, up to the
order of its clauses, for any selection and completion. -/
def directAt (A : Sym → Prop) (c : Completion) :
    Correspondence (Staging.direct (fun _ : Unit => [neg .c]) First.P) Pair.P A c :=
  Correspondence.reindex
    (fun | .inl () => .y | .inr () => .x)
    (fun | .x => .inr () | .y => .inl ())
    (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
    (fun i => by cases i <;> rfl)
    (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
    A c

/-! ### Under closure on `c` -/

namespace ClosedStaged

/-- The explicit staged programme under closure: `Ψ' = [−c]`, and no clause for the execution of
`[+c]`, which has no class. -/
def Q : Unit ⊕ Empty → Clause Sym :=
  Sum.elim (fun _ => [neg .c]) Empty.elim

/-- The staged programme, `[−c]` next to the execution of `[+c]` closed on `c`, corresponds to
`Q`. -/
noncomputable def staged :
    Correspondence (Staging.staged (fun _ : Unit => [neg .c]) First.P (rep First.P onlyC .closed))
      Q onlyC .closed :=
  First.closedListing.stagedCorrespondence (fun _ => [neg .c]) Empty.elim (fun e => e.elim) onlyC
    .closed

theorem noPartner (i : Unit ⊕ Empty) (k : Nat) (a : Literal Sym)
    (hk : (Q i)[k]? = some (.literal a)) : ¬ HasPartner Q a :=
  no_partner [lit .neg .c]
    (fun i => by
      cases i with
      | inl u =>
        cases u
        decide
      | inr e => exact e.elim)
    (by decide) hk

/-- **No class**: `−c` must be linked, and it has no partner. -/
theorem not_accepted (δ : Interaction (Unit ⊕ Empty)) : ¬ δ.Accepted Q onlyC .closed := by
  intro h
  rcases h.admissible.single_or_pair (fun _ => 0) (requiredAt_of_no_partner _ noPartner) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, -, ha, hb, -, hab⟩
  · rcases i with ⟨⟩ | e
    · exact absurd h (single_not_accepted (k := 0) (a := lit .neg .c) rfl rfl)
    · exact e.elim
  · exact noPartner _ _ _ ha ⟨j, _, b, hb, hab⟩

end ClosedStaged

/-- **No staged class under closure.** -/
theorem closed_staged_not_accepted
    (ε : Interaction (Unit ⊕ Execution First.P onlyC .closed)) :
    ¬ ε.Accepted (Staging.staged (fun _ : Unit => [neg .c]) First.P (rep First.P onlyC .closed))
      onlyC .closed :=
  fun h => ClosedStaged.not_accepted _ (ClosedStaged.staged.accepted_toFun ε h)

/-- **One direct class under closure**, `[−c]` linked to `[+c]`, as for `Examples.Pair` under
structural maximality. -/
def closedDirectListing :
    Listing (Staging.direct (fun _ : Unit => [neg .c]) First.P) onlyC .closed Unit :=
  (Pair.listing.change (maximal_iff_closed Competition.OnCounts.pair_onC)).transfer
    (directAt onlyC .closed)

theorem closed_direct_oneClass :
    OneClass (Staging.direct (fun _ : Unit => [neg .c]) First.P) onlyC .closed :=
  closedDirectListing.oneClass () fun _ => rfl

/-- On sets, the direct execution under closure is `{[]}`. -/
theorem closed_direct_resolventsAre :
    ResolventsAre (Staging.direct (fun _ : Unit => [neg .c]) First.P) onlyC .closed [[]] :=
  (directAt onlyC .closed).resolventsAre
    (Pair.resolventsAre.change (maximal_iff_closed Competition.OnCounts.pair_onC))

/-- **Not the same resolvents under closure**: the direct execution has the resolvent `[]`, and the
staged execution has no class. This negates the conclusion of `Staging.sameResolvents_closed` for
`A = C = {c}`, whose other hypothesis, `A ⊆ C`, holds; `c` is not private (`not_private`). -/
theorem closed_not_sameResolvents :
    ¬ SameResolvents
      (Staging.staged (fun _ : Unit => [neg .c]) First.P (rep First.P onlyC .closed)) onlyC .closed
      (Staging.direct (fun _ : Unit => [neg .c]) First.P) onlyC .closed := by
  intro h
  obtain ⟨-, h⟩ := sameResolvents_iff.1 h
  obtain ⟨ε, hε, -⟩ := h _ (closedDirectListing.accepted ())
  exact closed_staged_not_accepted ε hε

/-! ### Under structural maximality on all symbols -/

/-- The staged programme, `[−c]` next to the execution of `[+c]` structurally maximal on all
symbols, corresponds to the direct programme: the resolvent of the single class of `[+c]` is
`[+c]`. -/
noncomputable def maximalStaged :
    Correspondence (Staging.staged (fun _ : Unit => [neg .c]) First.P (rep First.P all .maximal))
      (Staging.direct (fun _ : Unit => [neg .c]) First.P) all .maximal :=
  First.maximalListing.stagedCorrespondence (fun _ => [neg .c]) First.P
    (fun _ => by
      show Clause.Variant ((single ()).resolvent First.P) [pos .c]
      rw [First.resolvent]
      exact Clause.Variant.refl _)
    all .maximal

/-- **One direct class under structural maximality**, `[−c]` linked to `[+c]`. -/
theorem maximal_direct_oneClass :
    OneClass (Staging.direct (fun _ : Unit => [neg .c]) First.P) all .maximal :=
  (directAt all .maximal).oneClass_iff.2 Pair.oneClass

/-- On sets, the direct execution under structural maximality is `{[]}`. -/
theorem maximal_direct_resolventsAre :
    ResolventsAre (Staging.direct (fun _ : Unit => [neg .c]) First.P) all .maximal [[]] :=
  (directAt all .maximal).resolventsAre Pair.resolventsAre

/-- **One staged class under structural maximality**, `[−c]` linked to the resolvent `[+c]`. -/
theorem maximal_staged_oneClass :
    OneClass (Staging.staged (fun _ : Unit => [neg .c]) First.P (rep First.P all .maximal)) all
      .maximal :=
  maximalStaged.oneClass_iff.2 maximal_direct_oneClass

/-- On sets, the staged execution under structural maximality is `{[]}`. -/
theorem maximal_staged_resolventsAre :
    ResolventsAre (Staging.staged (fun _ : Unit => [neg .c]) First.P (rep First.P all .maximal))
      all .maximal [[]] :=
  maximalStaged.resolventsAre maximal_direct_resolventsAre

/-- **The same resolvents under structural maximality.** -/
theorem maximal_sameResolvents :
    SameResolvents
      (Staging.staged (fun _ : Unit => [neg .c]) First.P (rep First.P all .maximal)) all .maximal
      (Staging.direct (fun _ : Unit => [neg .c]) First.P) all .maximal :=
  maximalStaged.sameResolvents

/-- **The same counts under structural maximality.** -/
theorem maximal_sameCounts :
    SameCounts
      (Staging.staged (fun _ : Unit => [neg .c]) First.P (rep First.P all .maximal)) all .maximal
      (Staging.direct (fun _ : Unit => [neg .c]) First.P) all .maximal :=
  maximalStaged.sameCounts

end Stranding

end Examples

end TranscendentalSyntax
