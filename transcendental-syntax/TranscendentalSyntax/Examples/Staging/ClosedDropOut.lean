import TranscendentalSyntax.Examples.Staging.DropOut
import TranscendentalSyntax.Examples.Staging.ClosedCompetition
import TranscendentalSyntax.Staging.Counting

/-!
# Drop-out does not occur under closure

The right bracketing of the triple `ℬ = ([−e], K, G)` of `Examples/Staging/DropOut.lean`, computed there
under structural maximality on all symbols, computed again under closure. `K = [−c, +c, +c, +e]`
and `G = [+b, +b']`. `Ψ = K + G` executes first, closed on `{c}` (`Examples.onlyC`); `Ψ' = [−e]` is
kept, and the second stage is closed on `{c, e}` (`Examples.cAndE`). In the notation of
`Staging/Counting.lean`, where the first stage selects `A` and the second `C ⊇ A`, here
`A = {c}` and `C = {c, e}`.

* **The first stage** has one class, `G` alone (`DropOut.First.closedListing`). `K` is the only
  clause with literals on `c`, and it has two `+c` for one `−c`, so it occurs in no accepted
  interaction (`DropOut.First.not_mem_k_closed`, by
  `Interaction.stuckClause_not_mem_instances_closed`). The literals of `G` are not on `c`, so
  closure on `c` does not require them.
* **The staged programme** corresponds to `[−e] + G` (`DropOut.Staged.stagedClosed`). It has one
  class, `G` alone (`DropOut.Staged.closedListing`): `−e` is on `e`, so it must be linked, and it
  has no partner, so `[−e]` alone is not complete (`DropOut.Staged.closed_not_complete_lone`).
* **The direct programme** `[−e] + K + G` is the union of the triple up to the order of its clauses
  (`DropOut.directAt`). It has one class, `G` alone (`DropOut.Union.closedListing`): `K` is stuck
  again, and the only partner of `−e` is the `+e` of `K`.
* **So the direct and the staged execution have the same counts** (`DropOut.closed_sameCounts`)
  **and the same resolvents**, `{G}` (`DropOut.closed_sameResolvents`). The symbol `c` is private
  to the first stage, since `Ψ'` has no literal on `c` (`DropOut.private_c`), so the same
  resolvents are also an instance of `Staging.sameResolvents_closed`, which is how
  `DropOut.closed_sameResolvents` is proved.
* **On every symbol.** With both stages closed on every symbol (`Examples.all`), neither execution
  has a class (`DropOut.allClosed_staged_not_accepted`, `DropOut.allClosed_direct_not_accepted`):
  the literals of `G` must be linked too, and they have no partner. The first stage has no class
  (`DropOut.First.allClosed_not_accepted`), so the staged programme corresponds to `[−e]` alone
  (`DropOut.AllStaged.staged`), whose literal must be linked and has no partner. So the two
  executions agree on counts (`DropOut.allClosed_sameCounts`), and so on sets
  (`Execution.SameCounts.sameResolvents`).

**Why closure has no drop-out.** Under structural maximality the staged execution gains the
resolvent `[−e]`, so the two executions differ on sets (`DropOut.not_sameResolvents`): `K`, which
carries the only partner of `−e`, produces no class of the first stage, so `−e` has no partner in
the staged programme, and structural maximality stops requiring it. Closure requires `−e` by its
symbol, in the staged programme as in the direct one, so `[−e]` alone is complete in neither, and
neither execution has the resolvent `[−e]`. Under closure, staging never adds a resolvent
(`Staging.exists_variant_direct_closed`); here it loses none either.

Sources. The paper's Example 3.5(2) (`ex:eligibility`, drop-out): "`Ψ = K ⊎ G` and `Ψ' = [−e]`.
By Lemma 3.3, `K` lies in no class, so `Ex(Ψ) = G` and `S = {[−e], G}`. In the union, the only
partner of `−e` is the `+e` of `K` […]. So no class contains `[−e]`, and `U = {G}`", where the
paper's saturation is structural maximality. Lemma 3.3 (`lem:stuck`, item F35) holds for closure
as well (`Interaction.stuckClause_not_mem_instances_closed`). The design note,
`docs/reconstruction.md`, §4.2, item 1: structural maximality's requirement shrinks when the
clauses that carry a required literal's partners "produce no first-stage class (drop-out)", while
closure's "depends only on symbols and survives staging". The computation under closure is the
first hand computation of item C1 of the scope audit (`docs/scope-audit.md`). The paper's nullary
colours are literals here, whose argument is the constant `nil`.
-/

namespace TranscendentalSyntax

namespace Examples

open Interaction Execution

/-- The symbols `c` and `e`. -/
def cAndE : Sym → Prop :=
  fun s => s = .c ∨ s = .e

/-- **Fewer symbols.** When the literals required on all symbols in every clause occurring in an
interaction are at one position, so are those required on any selection. -/
theorem requiredAt_of_all {ι : Type} {P : ι → Clause Sym} {p : ι → Nat} {A : Sym → Prop}
    {δ : Interaction ι} (h : RequiredAt p P all δ) : RequiredAt p P A δ :=
  fun i hi k a hk _ hpart => h i hi k a hk trivial hpart

namespace DropOut

/-- **`c` is private to the first stage**: `Ψ' = [−e]` has no literal on `c`. -/
theorem private_c : Staging.Private (fun _ : Unit => [neg .e]) onlyC := by
  intro _ p b hb hc
  rcases p with _ | p <;> simp [neg] at hb
  subst hb
  simp [lit, onlyC] at hc

/-! ### The first stage: `K + G` -/

namespace First

/-- **`K` is stuck under closure** (Lemma 3.3): when `c` is selected, no accepted interaction has
an instance of it. -/
theorem not_mem_k_closed {A : Sym → Prop} (hc : A .c) {δ : Interaction Idx}
    (h : δ.Accepted P A .closed) : Idx.k ∉ δ.instances :=
  fun hk => stuckClause_not_mem_instances_closed (by decide) hc
    (only_k fun i => by cases i <;> simp [P]) h.admissible h.complete _ hk rfl

/-- Under closure on a selection that contains `c`, every accepted interaction is `G` alone. -/
theorem eq_single_g_closed {A : Sym → Prop} (hc : A .c) {δ : Interaction Idx}
    (h : δ.Accepted P A .closed) : δ = single .g := by
  rcases h.admissible.single_or_pair _ (requiredAt_of_all (requiredAt (not_mem_k_closed hc h)))
    with ⟨i, rfl⟩ | ⟨i, j, a, b, -, ha, hb, -, hab⟩
  · cases i
    · exact absurd (List.mem_singleton_self _) (not_mem_k_closed hc h)
    · rfl
  · exfalso
    cases i <;> cases j <;> simp [P, K, TripleA.G, pos, neg] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab

/-- **One class under closure on `c`**, `G` alone: the literals of `G` are not on `c`. -/
def closedListing : Listing P onlyC .closed Unit where
  classes _ := single .g
  accepted _ := single_accepted fun k a hk (hreq : a.symbol = .c) => by
    rcases k with _ | _ | k <;> simp [P, TripleA.G, pos] at hk <;> subst hk <;> simp [lit] at hreq
  distinct _ _ _ := rfl
  exhaustive δ h := ⟨(), by rw [eq_single_g_closed (A := onlyC) rfl h]; exact ⟨Iso.refl _⟩⟩

/-- **No class under closure on every symbol**: `G` alone leaves `+b` unlinked. -/
theorem allClosed_not_accepted (δ : Interaction Idx) : ¬ δ.Accepted P all .closed := by
  intro h
  have hg := eq_single_g_closed trivial h
  subst hg
  exact absurd h (single_not_accepted (k := 0) (a := lit .pos .b) rfl trivial)

/-- The execution of `K + G` closed on every symbol has no class. -/
def allClosedListing : Listing P all .closed Empty where
  classes e := e.elim
  accepted e := e.elim
  distinct e := e.elim
  exhaustive δ h := absurd h (allClosed_not_accepted δ)

end First

/-! ### The staged programme: `[−e] + G` -/

namespace Staged

/-- The staged programme, `[−e]` next to the execution of `K + G` closed on `c`, corresponds to
`Q = [−e] + G`, under closure on `c` and `e`. -/
noncomputable def stagedClosed :
    Correspondence (Staging.staged (fun _ : Unit => [neg .e]) First.P (rep First.P onlyC .closed))
      Q cAndE .closed :=
  First.closedListing.stagedCorrespondence (fun _ => [neg .e]) (fun _ => TripleA.G)
    (fun _ => by
      show Clause.Variant ((single First.Idx.g).resolvent First.P) TripleA.G
      rw [First.resolvent]
      exact Clause.Variant.refl _)
    cAndE .closed

/-- **`[−e]` alone is not complete under closure on `c` and `e`**: its literal is on `e` and
unlinked. Under structural maximality it is a class (`listing`), since its literal has no partner
in `Q`. -/
theorem closed_not_complete_lone :
    ¬ (single (Sum.inl () : Unit ⊕ Unit)).Complete Q cAndE .closed :=
  fun h => single_complete_iff.1 h 0 (lit .neg .e) rfl (Or.inr rfl)

/-- **One class under closure on `c` and `e`**, `G` alone. -/
def closedListing : Listing Q cAndE .closed Unit where
  classes _ := single (.inr ())
  accepted _ := single_accepted fun k a hk (hreq : a.symbol = .c ∨ a.symbol = .e) => by
    rcases k with _ | _ | k <;> simp [Q, TripleA.G, pos] at hk <;> subst hk <;> simp [lit] at hreq
  distinct _ _ _ := rfl
  exhaustive δ h := by
    rcases h.admissible.single_or_pair (fun _ => 0)
        (requiredAt_of_no_partner _ fun _ _ _ hk => noPartner hk) with
      ⟨i, rfl⟩ | ⟨i, j, a, b, -, ha, hb, -, hab⟩
    · rcases i with ⟨⟩ | ⟨⟩
      · exact absurd h.complete closed_not_complete_lone
      · exact ⟨(), ⟨Iso.refl _⟩⟩
    · exact absurd ⟨j, _, b, hb, hab⟩ (noPartner ha)

end Staged

/-! ### The direct programme: `[−e] + K + G` -/

/-- The direct programme, `[−e]` next to `K + G`, is the union, up to the order of its clauses, for
any selection and completion. -/
def directAt (A : Sym → Prop) (c : Completion) :
    Correspondence (Staging.direct (fun _ : Unit => [neg .e]) First.P) Union.P A c :=
  Correspondence.reindex
    (fun | .inl () => .ne | .inr .k => .k | .inr .g => .g)
    (fun | .ne => .inl () | .k => .inr .k | .g => .inr .g)
    (fun i => by
      cases i with
      | inl u => rfl
      | inr i => cases i <;> rfl)
    (fun i => by cases i <;> rfl)
    (fun i => by
      cases i with
      | inl u => rfl
      | inr i => cases i <;> rfl)
    A c

namespace Union

/-- **`K` is stuck under closure** (Lemma 3.3): when `c` is selected, no accepted interaction has
an instance of it. -/
theorem not_mem_k_closed {A : Sym → Prop} (hc : A .c) {δ : Interaction Idx}
    (h : δ.Accepted P A .closed) : Idx.k ∉ δ.instances :=
  fun hk => stuckClause_not_mem_instances_closed (by decide) hc
    (only_k fun i => by cases i <;> simp [P]) h.admissible h.complete _ hk rfl

/-- Under closure on a selection that contains `c` and `e`, every accepted interaction is `G`
alone: `[−e]` alone leaves `−e` unlinked, and its only partner is in `K`, which is stuck. -/
theorem eq_single_g_closed {A : Sym → Prop} (hc : A .c) (he : A .e) {δ : Interaction Idx}
    (h : δ.Accepted P A .closed) : δ = single .g := by
  rcases h.admissible.single_or_pair _ (requiredAt_of_all (requiredAt (not_mem_k_closed hc h)))
    with ⟨i, rfl⟩ | ⟨i, j, a, b, -, ha, hb, -, hab⟩
  · cases i
    · exact absurd h (single_not_accepted (k := 0) (a := lit .neg .e) rfl he)
    · exact absurd (List.mem_singleton_self _) (not_mem_k_closed hc h)
    · rfl
  · exfalso
    cases i <;> cases j <;> simp [P, K, TripleA.G, pos, neg] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab

/-- **One class under closure on `c` and `e`**, `G` alone. -/
def closedListing : Listing P cAndE .closed Unit where
  classes _ := single .g
  accepted _ := single_accepted fun k a hk (hreq : a.symbol = .c ∨ a.symbol = .e) => by
    rcases k with _ | _ | k <;> simp [P, TripleA.G, pos] at hk <;> subst hk <;> simp [lit] at hreq
  distinct _ _ _ := rfl
  exhaustive δ h := ⟨(), by rw [eq_single_g_closed (Or.inl rfl) (Or.inr rfl) h]; exact ⟨Iso.refl _⟩⟩

/-- **No class under closure on every symbol**: `G` alone leaves `+b` unlinked. -/
theorem allClosed_not_accepted (δ : Interaction Idx) : ¬ δ.Accepted P all .closed := by
  intro h
  have hg := eq_single_g_closed trivial trivial h
  subst hg
  exact absurd h (single_not_accepted (k := 0) (a := lit .pos .b) rfl trivial)

/-- The execution of `[−e] + K + G` closed on every symbol has no class. -/
def allClosedListing : Listing P all .closed Empty where
  classes e := e.elim
  accepted e := e.elim
  distinct e := e.elim
  exhaustive δ h := absurd h (allClosed_not_accepted δ)

end Union

/-! ### The two executions under closure -/

/-- **The same counts under closure**: one class on each side, `G` alone. -/
theorem closed_sameCounts :
    SameCounts
      (Staging.staged (fun _ : Unit => [neg .e]) First.P (rep First.P onlyC .closed)) cAndE .closed
      (Staging.direct (fun _ : Unit => [neg .e]) First.P) cAndE .closed :=
  (Staged.closedListing.transfer Staged.stagedClosed).sameCounts
    (Union.closedListing.transfer (directAt cAndE .closed)) id id (fun _ => rfl) (fun _ => rfl)
    (fun _ => by
      refine (Union.closedListing.resolvent_transfer (directAt cAndE .closed) ()).trans
        ((Clause.Variant.trans ?_
          (Staged.closedListing.resolvent_transfer Staged.stagedClosed ()).symm))
      show Clause.Variant ((single Union.Idx.g).resolvent Union.P)
        ((Staged.classes .inert).resolvent Staged.Q)
      rw [Union.resolvent, Staged.resolvent]
      exact Clause.Variant.refl _)

/-- **The same resolvents under closure**, `{G}`. The symbol `c` is private to the first stage,
so this is an instance of `Staging.sameResolvents_closed`; it also follows from
`closed_sameCounts`. -/
theorem closed_sameResolvents :
    SameResolvents
      (Staging.staged (fun _ : Unit => [neg .e]) First.P (rep First.P onlyC .closed)) cAndE .closed
      (Staging.direct (fun _ : Unit => [neg .e]) First.P) cAndE .closed :=
  Staging.sameResolvents_closed (fun _ h => Or.inl h) private_c

/-! ### Both stages on every symbol -/

namespace AllStaged

/-- The explicit staged programme on every symbol: `[−e]`, and no clause for the execution of
`K + G`, which has no class. -/
def Q : Unit ⊕ Empty → Clause Sym :=
  Sum.elim (fun _ => [neg .e]) Empty.elim

/-- The staged programme, `[−e]` next to the execution of `K + G` closed on every symbol,
corresponds to `Q`. -/
noncomputable def staged :
    Correspondence (Staging.staged (fun _ : Unit => [neg .e]) First.P (rep First.P all .closed))
      Q all .closed :=
  First.allClosedListing.stagedCorrespondence (fun _ => [neg .e]) Empty.elim (fun e => e.elim) all
    .closed

theorem noPartner (i : Unit ⊕ Empty) (k : Nat) (a : Literal Sym)
    (hk : (Q i)[k]? = some (.literal a)) : ¬ HasPartner Q a :=
  no_partner [lit .neg .e]
    (fun i => by
      cases i with
      | inl u =>
        cases u
        decide
      | inr e => exact e.elim)
    (by decide) hk

/-- **No class**: `[−e]` alone leaves `−e` unlinked, and it has no partner. -/
theorem not_accepted (δ : Interaction (Unit ⊕ Empty)) : ¬ δ.Accepted Q all .closed := by
  intro h
  rcases h.admissible.single_or_pair (fun _ => 0) (requiredAt_of_no_partner _ noPartner) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, -, ha, hb, -, hab⟩
  · rcases i with ⟨⟩ | e
    · exact absurd h (single_not_accepted (k := 0) (a := lit .neg .e) rfl trivial)
    · exact e.elim
  · exact noPartner _ _ _ ha ⟨j, _, b, hb, hab⟩

/-- The execution of `Q` closed on every symbol has no class. -/
def listing : Listing Q all .closed Empty where
  classes e := e.elim
  accepted e := e.elim
  distinct e := e.elim
  exhaustive δ h := absurd h (not_accepted δ)

end AllStaged

/-- **No staged class on every symbol.** -/
theorem allClosed_staged_not_accepted
    (ε : Interaction (Unit ⊕ Execution First.P all .closed)) :
    ¬ ε.Accepted (Staging.staged (fun _ : Unit => [neg .e]) First.P (rep First.P all .closed)) all
      .closed :=
  fun h => AllStaged.not_accepted _ (AllStaged.staged.accepted_toFun ε h)

/-- **No direct class on every symbol.** -/
theorem allClosed_direct_not_accepted (δ : Interaction (Unit ⊕ First.Idx)) :
    ¬ δ.Accepted (Staging.direct (fun _ : Unit => [neg .e]) First.P) all .closed :=
  fun h => Union.allClosed_not_accepted _ ((directAt all .closed).accepted_toFun δ h)

/-- The direct execution on every symbol has no class. -/
def allClosedDirectListing :
    Listing (Staging.direct (fun _ : Unit => [neg .e]) First.P) all .closed Empty :=
  Union.allClosedListing.transfer (directAt all .closed)

/-- **The same counts on every symbol**: neither execution has a class. -/
theorem allClosed_sameCounts :
    SameCounts
      (Staging.staged (fun _ : Unit => [neg .e]) First.P (rep First.P all .closed)) all .closed
      (Staging.direct (fun _ : Unit => [neg .e]) First.P) all .closed :=
  (AllStaged.listing.transfer AllStaged.staged).sameCounts allClosedDirectListing id id
    (fun _ => rfl) (fun _ => rfl) (fun e => e.elim)

end DropOut

end Examples

end TranscendentalSyntax
