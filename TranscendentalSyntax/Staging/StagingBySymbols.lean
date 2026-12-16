import TranscendentalSyntax.Staging.MaximalStaging
import TranscendentalSyntax.Execution.Reindexing

/-!
# Staging by symbols

Executing the symbols `A` and then the symbols `B` of one programme `Φ`, against executing `A ∪ B`
at once. The first stage is the execution of `Φ` on `A`; the second stage runs over its classes,
each standing for its resolvent: the programme `Execution.resolvent Φ A c`. This is the generic
staging of `Staging/Staging.lean` with no rest (`noRest`), first-stage symbols `A` and
second-stage symbols `A ∪ B`.

**Structural maximality.** The condition is `KeepsPartnersInResolvents`, written (Lc). Let `u` be
the `p`-th unlinked occurrence of a first-stage class's representative, holding a literal `r` with
a symbol of `B` that is complementary to a literal of `Φ`. Then the `p`-th item of the class's
resolvent is complementary to a literal of the resolvent of some class.

* (Lc) is (L1\*) of `Staging/MaximalStaging.lean` for this staging
  (`keepsDirectPartners_noRest_iff`): with no rest, (Sep) and (L2) hold trivially
  (`separated_noRest`, `findsPartners_noRest`), and an unlinked literal with a symbol of `A`
  has no complementary literal in `Φ`, since its class is structurally maximal on `A`.
* The second stage on `B` and on `A ∪ B` accept the same interactions, so they have the same
  classes and resolvents (`sameCounts_secondStage`). The reason is the paper's Corollary 2.18:
  in the resolvents of the first stage, no literal with a symbol of `A` is complementary to a
  literal of a resolvent (`noPartnersOn_resolvent`).
* Under (Lc), executing `A` and then `B` gives the same resolvents as executing `A ∪ B` at once
  (`sameResolvents_twoStages`). Under the rigidity hypothesis of Proposition 4.18 as well
  (`RigidSecondStage`), it gives the same counts (`sameCounts_twoStages`).

**Closure.** With no condition, executing `A` and then `B` gives the same resolvents as executing
`A ∪ B` at once (`sameResolvents_twoStages_closed`), and under the rigidity hypothesis the same
counts (`sameCounts_twoStages_closed`). The second stage on `B` and on `A ∪ B` agree because
closed resolvents keep no literal with a symbol of `A` (`private_resolvent_closed`).

**Readings.** Two readings of one programme that accept the same interactions have the same counts
(`Execution.sameCounts_of_accepted_iff`).

Sources. The paper's Proposition 4.18 (`prop:colour`): "If (Lc) holds, then
`Ex_B(Ex_A(Φ)) ≡_E Ex_{A∪B}(Φ)`. If moreover every `A`-class whose star labels a vertex of a
correct saturated `B`-diagram over `Ex_A(Φ)` fixes its free ports under all its automorphisms,
then `Ex_B(Ex_A(Φ)) ≡_N Ex_{A∪B}(Φ)`". The paper's (Lc): "for every `A`-class `κ` of `Φ` and
every free port of `δ_κ` whose template `r` has a colour in `B`: if `r` is dual for `B` to some ray
of `Φ`, then `u_κ(r)` is dual for `B` to some ray of `Ex_A(Φ)`". The paper assumes `A` and `B`
disjoint and closed under `op`, and `Φ` objective. The proofs here do not use disjointness; the
other two hold by construction, since symbols are selected by name and signs occur only at the
head of a literal. Its proof sketch runs the second stage on `B`; the identification
with the second stage on `A ∪ B` is the step "a ray with a colour in `B` has no partner for `A`,
and conversely", made precise by Corollary 2.18 (`cor:exposed`). The closure case is
`docs/reconstruction.md`, §4.2, item 2 ("Staging by symbols holds with no premise"), here with its
counts under rigidity as well.
-/

namespace TranscendentalSyntax

universe u w v

namespace Execution

variable {Symbol : Type v} {ι : Type u} [DecidableEq Symbol] {P : ι → Clause Symbol}
  {A A' : Symbol → Prop} {c c' : Completion}

/-- The classes of one reading as classes of another that accepts the same interactions. -/
def ofAccepted (h : ∀ δ : Interaction ι, δ.Accepted P A c ↔ δ.Accepted P A' c') :
    Execution P A c → Execution P A' c' :=
  Quotient.lift (fun δ => mk P A' c' δ.1 ((h δ.1).1 δ.2)) fun _ _ hi => Quotient.sound hi

/-- Two readings of one programme that accept the same interactions have the same counts. -/
theorem sameCounts_of_accepted_iff
    (h : ∀ δ : Interaction ι, δ.Accepted P A c ↔ δ.Accepted P A' c') :
    SameCounts P A c P A' c' := by
  refine sameCounts_iff_exists_bijective.2 ⟨ofAccepted h, fun κ κ' => ?_, fun κ' => ?_, fun κ => ?_⟩
  · induction κ using Quotient.inductionOn with
    | h δ =>
      induction κ' using Quotient.inductionOn with
      | h δ' =>
        intro he
        exact Quotient.sound ((mk_eq_mk_iff ((h δ.1).1 δ.2) ((h δ'.1).1 δ'.2)).1 he)
  · induction κ' using Quotient.inductionOn with
    | h δ => exact ⟨mk P A c δ.1 ((h δ.1).2 δ.2), rfl⟩
  · induction κ using Quotient.inductionOn with
    | h δ =>
      exact (resolvent_mk_variant (A := A) (c := c) δ.2).trans
        (resolvent_mk_variant (A := A') (c := c') ((h δ.1).1 δ.2)).symm

end Execution

namespace Staging

open Interaction

variable {ι : Type u} {K : Type w} {Symbol : Type v}

/-! ### No rest -/

section NoRest

/-- The programme with no clause: the rest of a staging by symbols. -/
def noRest : Empty → Clause Symbol :=
  Empty.elim

theorem not_hasPartner_noRest (a : Literal Symbol) : ¬ HasPartner (noRest (Symbol := Symbol)) a :=
  fun ⟨j, _⟩ => j.elim

theorem separated_noRest (Ψ : ι → Clause Symbol) (A : Symbol → Prop) : Separated noRest Ψ A :=
  fun _ _ _ _ _ _ h => not_hasPartner_noRest _ h

theorem private_noRest (A : Symbol → Prop) : Private (noRest (Symbol := Symbol)) A :=
  fun j => j.elim

theorem findsPartners_noRest [DecidableEq Symbol] (Ψ : ι → Clause Symbol)
    (rep : K → Interaction ι) (C : Symbol → Prop) : FindsPartners noRest Ψ rep C :=
  fun j => j.elim

end NoRest

/-! ### The condition (Lc) -/

section Condition

variable [DecidableEq Symbol]

/-- **(Lc)** (Proposition 4.18). Let `u` be the `p`-th unlinked occurrence of a piece, holding a
literal `r` with a symbol of `B` that is complementary to a literal of `Φ`. Then the `p`-th item
of the piece's resolvent is a literal complementary to a literal of the resolvent of some piece.
In the paper's words: if the template `r` of a free port of `δ_κ` is dual for `B` to some ray of
`Φ`, then `u_κ(r)` is dual for `B` to some ray of `Ex_A(Φ)`. -/
def KeepsPartnersInResolvents (Φ : ι → Clause Symbol) (rep : K → Interaction ι)
    (B : Symbol → Prop) : Prop :=
  ∀ k (p : Nat) u r a, ((rep k).unlinked Φ)[p]? = some u → (rep k).literal Φ u = some r →
    ((rep k).resolvent Φ)[p]? = some (.literal a) → B r.symbol → HasPartner Φ r →
      HasPartner (fun k => (rep k).resolvent Φ) a

/-- **(Lc) is (L1\*) with no rest**, on the symbols `A ∪ B`, for pieces structurally maximal on
`A`. -/
theorem keepsDirectPartners_noRest_iff {Φ : ι → Clause Symbol} {rep : K → Interaction ι}
    {A B : Symbol → Prop} (hrep : ∀ k, (rep k).Complete Φ A .maximal) :
    KeepsDirectPartners noRest Φ rep (fun x => A x ∨ B x) ↔ KeepsPartnersInResolvents Φ rep B := by
  constructor
  · intro h k p u r a hu hr ha hB hpart
    rcases hasPartner_sumElim.1
        (h k p u r a hu hr ha (Or.inr hB) (hasPartner_sumElim.2 (Or.inr hpart))) with h' | h'
    · exact (not_hasPartner_noRest a h').elim
    · exact h'
  · intro h k p u r a hu hr ha hAB hpart
    have hpart' : HasPartner Φ r := (hasPartner_sumElim.1 hpart).resolve_left
      (not_hasPartner_noRest r)
    rcases hAB with hA | hB
    · exact (not_hasPartner_of_mem_unlinked (hrep k) (List.mem_of_getElem? hu) hr hA
        hpart').elim
    · exact hasPartner_sumElim.2 (Or.inr (h k p u r a hu hr ha hB hpart'))

end Condition

/-! ### The second stage on `B` and on `A ∪ B` -/

section SecondStage

variable {P : ι → Clause Symbol} {A B : Symbol → Prop} {δ : Interaction ι}

/-- No literal of `P` with a symbol of `A` is complementary to a literal of `P`. -/
def NoPartnersOn (P : ι → Clause Symbol) (A : Symbol → Prop) : Prop :=
  ∀ i (p : Nat) a, (P i)[p]? = some (.literal a) → A a.symbol → ¬ HasPartner P a

theorem Private.noPartnersOn (h : Private P A) : NoPartnersOn P A :=
  fun i p a ha hA _ => h i p a ha hA

/-- The literal at an occurrence of an interaction is a literal of the programme. -/
theorem exists_getElem?_of_literal {o : Occurrence} {a : Literal Symbol}
    (h : δ.literal P o = some a) : ∃ i, (P i)[o.pos]? = some (.literal a) := by
  obtain ⟨i, -, hi⟩ := item_eq_some.1 (literal_eq_some.1 h)
  exact ⟨i, hi⟩

/-- When no literal with a symbol of `A` has a partner, the links admissible on `A ∪ B` are those
admissible on `B`. -/
theorem admissible_or_iff (h : NoPartnersOn P A) :
    δ.Admissible P (fun x => A x ∨ B x) ↔ δ.Admissible P B := by
  constructor
  · intro hδ
    refine ⟨hδ.nonempty, fun l hl => ?_, hδ.disjoint, hδ.connected⟩
    obtain ⟨a, b, ha, hb, hAB, hab⟩ := hδ.complementary l hl
    refine ⟨a, b, ha, hb, hAB.resolve_left fun hA => ?_, hab⟩
    obtain ⟨i, hi⟩ := exists_getElem?_of_literal ha
    obtain ⟨j, hj⟩ := exists_getElem?_of_literal hb
    exact h i _ a hi hA ⟨j, _, b, hj, hab⟩
  · intro hδ
    refine ⟨hδ.nonempty, fun l hl => ?_, hδ.disjoint, hδ.connected⟩
    obtain ⟨a, b, ha, hb, hB, hab⟩ := hδ.complementary l hl
    exact ⟨a, b, ha, hb, Or.inr hB, hab⟩

/-- When no literal with a symbol of `A` has a partner, structural maximality on `A ∪ B` is
structural maximality on `B`. -/
theorem complete_or_iff (h : NoPartnersOn P A) :
    δ.Complete P (fun x => A x ∨ B x) .maximal ↔ δ.Complete P B .maximal := by
  constructor
  · intro hc o a ha ⟨hB, hp⟩
    exact hc o a ha ⟨Or.inr hB, hp⟩
  · intro hc o a ha ⟨hAB, hp⟩
    refine hc o a ha ⟨hAB.resolve_left fun hA => ?_, hp⟩
    obtain ⟨i, hi⟩ := exists_getElem?_of_literal ha
    exact h i _ a hi hA hp

/-- When no literal has a symbol of `A`, every completion on `A ∪ B` is the completion on `B`. -/
theorem complete_or_iff_of_private (h : Private P A) (c : Completion) :
    δ.Complete P (fun x => A x ∨ B x) c ↔ δ.Complete P B c := by
  have hreq : ∀ o a, δ.literal P o = some a →
      (c.Requires P (fun x => A x ∨ B x) a ↔ c.Requires P B a) := by
    intro o a ha
    obtain ⟨i, hi⟩ := exists_getElem?_of_literal ha
    have hA : ¬ A a.symbol := h i _ a hi
    cases c with
    | all => exact Iff.rfl
    | closed => exact or_iff_right hA
    | maximal => exact and_congr_left' (or_iff_right hA)
  exact ⟨fun hc o a ha hr => hc o a ha ((hreq o a ha).2 hr),
    fun hc o a ha hr => hc o a ha ((hreq o a ha).1 hr)⟩

/-- When no literal with a symbol of `A` has a partner, the interactions accepted on `A ∪ B` under
structural maximality are those accepted on `B`. -/
theorem accepted_or_iff (h : NoPartnersOn P A) :
    δ.Accepted P (fun x => A x ∨ B x) .maximal ↔ δ.Accepted P B .maximal :=
  ⟨fun hδ => ⟨(admissible_or_iff h).1 hδ.admissible, hδ.solvable,
      (complete_or_iff h).1 hδ.complete⟩,
    fun hδ => ⟨(admissible_or_iff h).2 hδ.admissible, hδ.solvable,
      (complete_or_iff h).2 hδ.complete⟩⟩

/-- When no literal has a symbol of `A`, the interactions accepted on `A ∪ B` are those accepted
on `B`, for every completion. -/
theorem accepted_or_iff_of_private (h : Private P A) (c : Completion) :
    δ.Accepted P (fun x => A x ∨ B x) c ↔ δ.Accepted P B c :=
  ⟨fun hδ => ⟨(admissible_or_iff h.noPartnersOn).1 hδ.admissible, hδ.solvable,
      (complete_or_iff_of_private h c).1 hδ.complete⟩,
    fun hδ => ⟨(admissible_or_iff h.noPartnersOn).2 hδ.admissible, hδ.solvable,
      (complete_or_iff_of_private h c).2 hδ.complete⟩⟩

variable [DecidableEq Symbol]

/-- **Corollary 2.18 for an execution.** In the resolvents of the execution on `A`, no literal with
a symbol of `A` is complementary to a literal of a resolvent. -/
theorem noPartnersOn_resolvent (Φ : ι → Clause Symbol) (A : Symbol → Prop) :
    NoPartnersOn (Execution.resolvent Φ A .maximal) A :=
  fun κ _ _ ha hA => not_hasPartner_resolvents (rep := Execution.rep Φ A .maximal)
    (Execution.rep_accepted Φ A .maximal κ).complete ha hA

/-- Closed resolvents keep no literal with a symbol of `A`. -/
theorem private_resolvent_closed (Φ : ι → Clause Symbol) (A : Symbol → Prop) :
    Private (Execution.resolvent Φ A .closed) A := by
  intro κ p b hb hA
  obtain ⟨u, r, hu, hr, σ, rfl⟩ := exists_unlinked_of_getElem?_resolvent hb
  exact (mem_unlinked.1 (List.mem_of_getElem? hu)).2
    ((Execution.rep_accepted Φ A .closed κ).complete u r hr hA)

/-- **The second stage on `B` and on `A ∪ B`.** Under structural maximality, they accept the same
interactions over the resolvents of the first stage, so they have the same counts. -/
theorem sameCounts_secondStage (Φ : ι → Clause Symbol) (A B : Symbol → Prop) :
    Execution.SameCounts (Execution.resolvent Φ A .maximal) B .maximal
      (Execution.resolvent Φ A .maximal) (fun x => A x ∨ B x) .maximal :=
  Execution.sameCounts_of_accepted_iff fun _ => (accepted_or_iff (noPartnersOn_resolvent Φ A)).symm

/-- **The second stage on `B` and on `A ∪ B`, under closure**, have the same counts. -/
theorem sameCounts_secondStage_closed (Φ : ι → Clause Symbol) (A B : Symbol → Prop) :
    Execution.SameCounts (Execution.resolvent Φ A .closed) B .closed
      (Execution.resolvent Φ A .closed) (fun x => A x ∨ B x) .closed :=
  Execution.sameCounts_of_accepted_iff fun _ =>
    (accepted_or_iff_of_private (private_resolvent_closed Φ A) .closed).symm

end SecondStage

/-! ### Two stages against one -/

section TwoStages

variable [DecidableEq Symbol]

/-- The resolvents of the first stage, as the staged programme with no rest. -/
noncomputable def stagedCorrespondence (Φ : ι → Clause Symbol) (A C : Symbol → Prop)
    (c c' : Completion) :
    Execution.Correspondence (Execution.resolvent Φ A c) (staged noRest Φ (Execution.rep Φ A c))
      C c' :=
  Execution.Correspondence.reindex (P := Execution.resolvent Φ A c)
    (Q := staged noRest Φ (Execution.rep Φ A c)) Sum.inr (Sum.elim Empty.elim id) (fun _ => rfl)
    (fun i => by cases i with | inl j => exact j.elim | inr _ => rfl) (fun _ => rfl) C c'

/-- The resolvents of the first stage and the staged programme with no rest have the same
counts. -/
theorem sameCounts_staged_noRest (Φ : ι → Clause Symbol) (A C : Symbol → Prop)
    (c c' : Completion) :
    Execution.SameCounts (Execution.resolvent Φ A c) C c' (staged noRest Φ (Execution.rep Φ A c))
      C c' :=
  let E := stagedCorrespondence Φ A C c c'
  Execution.sameCounts_iff_exists_bijective.2 ⟨E.execution, E.execution_injective,
    E.execution_surjective, fun κ => (E.resolvent_execution κ).symm⟩

/-- The programme, as the direct programme with no rest. -/
def directCorrespondence (Φ : ι → Clause Symbol) (C : Symbol → Prop) (c : Completion) :
    Execution.Correspondence Φ (direct noRest Φ) C c :=
  Execution.Correspondence.reindex (P := Φ) (Q := direct noRest Φ) Sum.inr
    (Sum.elim Empty.elim id) (fun _ => rfl)
    (fun i => by cases i with | inl j => exact j.elim | inr _ => rfl) (fun _ => rfl) C c

/-- The direct programme with no rest and the programme have the same counts. -/
theorem sameCounts_direct_noRest (Φ : ι → Clause Symbol) (C : Symbol → Prop) (c : Completion) :
    Execution.SameCounts (direct noRest Φ) C c Φ C c :=
  let E := (directCorrespondence Φ C c).symm
  Execution.sameCounts_iff_exists_bijective.2 ⟨E.execution, E.execution_injective,
    E.execution_surjective, fun κ => (E.resolvent_execution κ).symm⟩

/-- **Proposition 4.18, on sets.** Under (Lc), executing `A` and then `B` gives the same resolvents
as executing `A ∪ B` at once. -/
theorem sameResolvents_twoStages {Φ : ι → Clause Symbol} {A B : Symbol → Prop}
    (hLc : KeepsPartnersInResolvents Φ (Execution.rep Φ A .maximal) B) :
    Execution.SameResolvents (Execution.resolvent Φ A .maximal) B .maximal
      Φ (fun x => A x ∨ B x) .maximal := by
  have h₁ := sameCounts_secondStage Φ A B
  have h₂ := sameCounts_staged_noRest Φ A (fun x => A x ∨ B x) .maximal .maximal
  have h₃ : Execution.SameResolvents (staged noRest Φ (Execution.rep Φ A .maximal))
      (fun x => A x ∨ B x) .maximal (direct noRest Φ) (fun x => A x ∨ B x) .maximal :=
    sameResolvents_of_keepsDirectPartners (fun _ h => Or.inl h) (separated_noRest Φ A)
      ((keepsDirectPartners_noRest_iff
        fun κ => (Execution.rep_accepted Φ A .maximal κ).complete).2 hLc)
      (findsPartners_noRest Φ _ _)
  have h₄ := sameCounts_direct_noRest Φ (fun x => A x ∨ B x) .maximal
  exact h₁.sameResolvents.trans (h₂.sameResolvents.trans (h₃.trans h₄.sameResolvents))

/-- **Staging by symbols under closure, on sets.** With no condition, executing `A` and then `B`
gives the same resolvents as executing `A ∪ B` at once. -/
theorem sameResolvents_twoStages_closed (Φ : ι → Clause Symbol) (A B : Symbol → Prop) :
    Execution.SameResolvents (Execution.resolvent Φ A .closed) B .closed
      Φ (fun x => A x ∨ B x) .closed := by
  have h₁ := sameCounts_secondStage_closed Φ A B
  have h₂ := sameCounts_staged_noRest Φ A (fun x => A x ∨ B x) .closed .closed
  have h₃ : Execution.SameResolvents (staged noRest Φ (Execution.rep Φ A .closed))
      (fun x => A x ∨ B x) .closed (direct noRest Φ) (fun x => A x ∨ B x) .closed :=
    Execution.sameResolvents_of_surjective
      (expandClosed_surjective (Ψ := Φ) (fun _ h => Or.inl h) (private_noRest A))
      (resolvent_expandClosed (fun _ h => Or.inl h))
  have h₄ := sameCounts_direct_noRest Φ (fun x => A x ∨ B x) .closed
  exact h₁.sameResolvents.trans (h₂.sameResolvents.trans (h₃.trans h₄.sameResolvents))

/-! ### Counts -/

/-- **The rigidity hypothesis of Proposition 4.18.** Let `κ` be a first-stage class that is an
instance of an interaction accepted by the second stage on `B`. Then every self-isomorphism of
its representative fixes the instance of each of its unlinked occurrences. In the paper's words:
every `A`-class whose star labels a vertex of a correct saturated `B`-diagram over `Ex_A(Φ)`
fixes its free ports under all its automorphisms. -/
def RigidSecondStage (Φ : ι → Clause Symbol) (A B : Symbol → Prop) (c : Completion) : Prop :=
  ∀ κ : Execution Φ A c, (∃ ε : Interaction (Execution Φ A c),
      ε.Accepted (Execution.resolvent Φ A c) B c ∧ κ ∈ ε.instances) →
    ∀ (f : Iso (Execution.rep Φ A c κ) (Execution.rep Φ A c κ)) u,
      u ∈ (Execution.rep Φ A c κ).unlinked Φ → f.toFun u.inst = u.inst

/-- The rigidity hypothesis of Proposition 4.18 gives (Rig) for staging by symbols, when the
second stage accepts on `A ∪ B` only what it accepts on `B`. -/
theorem rigid_noRest {Φ : ι → Clause Symbol} {A B : Symbol → Prop} {c : Completion}
    (hacc : ∀ ε : Interaction (Execution Φ A c),
      ε.Accepted (Execution.resolvent Φ A c) (fun x => A x ∨ B x) c →
        ε.Accepted (Execution.resolvent Φ A c) B c)
    (h : RigidSecondStage Φ A B c) :
    Rigid noRest Φ (Execution.rep Φ A c) (fun x => A x ∨ B x) c := by
  rintro k ⟨ε, hε, hk⟩
  exact h k ⟨(stagedCorrespondence Φ A (fun x => A x ∨ B x) c c).invFun ε,
    hacc _ ((stagedCorrespondence Φ A _ c c).accepted_invFun ε hε),
    List.mem_map.2 ⟨.inr k, hk, rfl⟩⟩

/-- **Proposition 4.18, on counts.** Under (Lc) and its rigidity hypothesis, executing `A` and then
`B` gives the same counts as executing `A ∪ B` at once. -/
theorem sameCounts_twoStages {Φ : ι → Clause Symbol} {A B : Symbol → Prop}
    (hLc : KeepsPartnersInResolvents Φ (Execution.rep Φ A .maximal) B)
    (hrig : RigidSecondStage Φ A B .maximal) :
    Execution.SameCounts (Execution.resolvent Φ A .maximal) B .maximal
      Φ (fun x => A x ∨ B x) .maximal := by
  have h₃ : Execution.SameCounts (staged noRest Φ (Execution.rep Φ A .maximal))
      (fun x => A x ∨ B x) .maximal (direct noRest Φ) (fun x => A x ∨ B x) .maximal :=
    sameCounts_of_keepsDirectPartners (fun _ h => Or.inl h) (separated_noRest Φ A)
      ((keepsDirectPartners_noRest_iff
        fun κ => (Execution.rep_accepted Φ A .maximal κ).complete).2 hLc)
      (findsPartners_noRest Φ _ _)
      (rigid_noRest (fun _ h => (accepted_or_iff (noPartnersOn_resolvent Φ A)).1 h) hrig)
  exact (sameCounts_secondStage Φ A B).trans
    ((sameCounts_staged_noRest Φ A _ .maximal .maximal).trans
      (h₃.trans (sameCounts_direct_noRest Φ _ .maximal)))

/-- **Staging by symbols under closure, on counts.** Under the rigidity hypothesis, executing `A`
and then `B` gives the same counts as executing `A ∪ B` at once. -/
theorem sameCounts_twoStages_closed {Φ : ι → Clause Symbol} {A B : Symbol → Prop}
    (hrig : RigidSecondStage Φ A B .closed) :
    Execution.SameCounts (Execution.resolvent Φ A .closed) B .closed
      Φ (fun x => A x ∨ B x) .closed := by
  have hAC : ∀ x, A x → A x ∨ B x := fun _ h => Or.inl h
  have hbij := expandClosed_bijective (Ψ := Φ) hAC (private_noRest A)
    (rigid_noRest (fun _ h =>
      (accepted_or_iff_of_private (private_resolvent_closed Φ A) .closed).1 h) hrig)
  have h₃ : Execution.SameCounts (staged noRest Φ (Execution.rep Φ A .closed))
      (fun x => A x ∨ B x) .closed (direct noRest Φ) (fun x => A x ∨ B x) .closed :=
    Execution.sameCounts_iff_exists_bijective.2 ⟨expandClosed hAC, hbij.1, hbij.2,
      fun κ => (resolvent_expandClosed hAC κ).symm⟩
  exact (sameCounts_secondStage_closed Φ A B).trans
    ((sameCounts_staged_noRest Φ A _ .closed .closed).trans
      (h₃.trans (sameCounts_direct_noRest Φ _ .closed)))

end TwoStages

end Staging

end TranscendentalSyntax
