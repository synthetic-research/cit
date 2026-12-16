import TranscendentalSyntax.Staging.Staging
import TranscendentalSyntax.Examples.Tools.Classes
import TranscendentalSyntax.Examples.Staging.Eligibility
import TranscendentalSyntax.Examples.Tools.Listing
import TranscendentalSyntax.Execution.Reindexing
import TranscendentalSyntax.Interactions.Invariance
import TranscendentalSyntax.Audit.Constellations
import TranscendentalSyntax.Audit.Orthogonality
import TranscendentalSyntax.Audit.Sharing
import TranscendentalSyntax.Audit.Staging
import TranscendentalSyntax.Audit.Statements
import TranscendentalSyntax.Audit.Witnesses
import TranscendentalSyntax.Sources.Correspondence
import TranscendentalSyntax.Sources.ES2022
import TranscendentalSyntax.Audit.PrintedRoots
import TranscendentalSyntax.Sources.Tests.Roots

/-!
# The instantiation example: failures of ES2022's Corollary 5.22 and the thesis's §69.46

The witness is the paper's instantiation example (Example 3.5(3), `ex:eligibility`), computed in
`Examples/Staging/Eligibility.lean` (MEC), read as the adjunction triple

  `(Φf, Φa, Φb) = ([−c(X), +e(X)], [+c(a)], [−e(b)] ⊎ [d])`,

with every colour selected (Section `sec:audit`, *Premises read by hand*). The ray `d` is
uncoloured.

* `Φf ⊎ Φa ⊎ Φb` has one class, `[d]` alone, whose entry is the roots `[d]`: so
  `Φf ⊥ Φa ⊎ Φb` holds for ⊥1 and ⊥R in both readings (`orthogonal_one_left`,
  `orthogonal_roots_left`). In the union, `+e(X)` has the partner `−e(b)`, so an accepted
  interaction must link both literals of an instance of `Φf`, which sets `X` to `a` and to `b`.
* `Ex(Φf ⊎ Φa) = [+e(a)]`, which is not dual to `−e(b)`, so `Ex(Φf ⊎ Φa) ⊎ Φb` has three classes,
  with the entries `[+e(a)]`, `[−e(b)]` and `[d]`. So `Ex(Φf ⊎ Φa) ⊥ Φb` fails for ⊥1 and ⊥R in both
  readings (`not_orthogonal_one_right`, `not_orthogonal_roots_right`).
* So **ES2022's Corollary 5.22** (p. 51) fails for ⊥1 and ⊥R in both readings, for selections
  closed under `op` (`not_corollary522_one`, `not_corollary522_roots`, F12). Its premise
  `Φa ⋒_A Φb = ∅` holds on the reading of Definition 3.15 stated in `Audit/Sharing`, since
  `Φa` and `Φb` have no variable (`ground_Φa`, `ground_Φb`).
* So does **the thesis's §69.46** (p. 331), whose orthogonality counts classes
  (`not_corollary6946_one`, `not_corollary6946_roots`). Its premise, read over `Φa ⊎ Φb`, holds
  since no ray of `Φa` is dual to a ray of `Φb` (`noSharedRays_ab`).
* **⊥R with the roots as printed** (`Test.printedRoots`, the old library's reading). `Φf` has the
  variable `X`, but only in coloured rays, so its translated programme has no term
  (`groundTerms_Φf`); `Φa` and `Φb` have no variable (`Ground.groundTerms`). So the union `Φf ⊎ Φa`
  and its execution have ground terms (`groundTerms_union`, `groundTerms_ex`), and on these
  constellations ⊥R as printed is ⊥R (`orthogonal_printedRoots_iff_roots`). The facts above hold
  as printed (`orthogonal_printedRoots_left`, `not_orthogonal_printedRoots_right`), and so do both
  failures (`not_corollary522_printedRoots`, `not_corollary6946_printedRoots`).
-/

namespace TranscendentalSyntax

namespace ES2022

namespace Adjunction

open Examples.Eligibility
open TranscendentalSyntax.Execution (Correspondence rep)

/-! ## The triple -/

/-- `Φf = [−c(X), +e(X)]`. -/
def Φf : Unit → Star Sym :=
  constellation fun _ => Ψ .ce

/-- `Φa = [+c(a)]`. -/
def Φa : Unit → Star Sym :=
  constellation fun _ => Ψ .ca

/-- `Φb = [−e(b)] ⊎ [d]`. -/
def Φb : Rest → Star Sym :=
  constellation Ψ'

theorem programme_Φb : programme Φb = Ψ' :=
  programme_constellation Ψ'

theorem ground_Φa : Ground Φa := ground_constellation .a fun _ _ => rfl

theorem ground_Φb : Ground Φb := ground_constellation .a fun i _ => by cases i <;> rfl

/-- Every colour is selected; its underlying symbols are all symbols. -/
theorem hS : underlyingSymbols (allColours (Symbol := Sym)) = all :=
  underlyingSymbols_allColours

/-! ## The union -/

/-- `Φf ⊎ (Φa ⊎ Φb)` is the direct programme `Ψ' + Ψ` of `Examples/Staging/Eligibility`. -/
def unionDirect :
    Correspondence (programme (union Φf (union Φa Φb))) (Staging.direct Ψ' Ψ) all .maximal :=
  Correspondence.reindex
    (fun | .inl () => .inr .ce | .inr (.inl ()) => .inr .ca | .inr (.inr j) => .inl j)
    (fun | .inl j => .inr (.inr j) | .inr .ce => .inl () | .inr .ca => .inr (.inl ()))
    (fun | .inl () => rfl | .inr (.inl ()) => rfl | .inr (.inr _) => rfl)
    (fun | .inl _ => rfl | .inr .ce => rfl | .inr .ca => rfl)
    (fun | .inl () => rfl | .inr (.inl ()) => rfl | .inr (.inr .eb) => rfl |
      .inr (.inr .d) => rfl)
    all .maximal

/-- The resolvents of the direct programme are `[d]`. -/
theorem resolventsAre_direct :
    Execution.ResolventsAre (Staging.direct Ψ' Ψ) all .maximal [[.term (.symbol .d)]] := by
  refine ⟨fun δ hδ => ?_, fun r hr => ?_⟩
  · obtain ⟨δ', hδ', ⟨e⟩⟩ := direct_maximal.complete δ hδ trivial
    rw [List.mem_singleton] at hδ'
    subst hδ'
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [← resolvent_direct_d]
    exact e.resolvent_variant _
  · rw [List.mem_singleton] at hr
    subst hr
    refine ⟨_, direct_maximal.accepted _ (List.mem_singleton_self _), ?_⟩
    rw [resolvent_direct_d]
    exact Clause.Variant.refl _

/-- The only clause of the union with a term is `[d]`. -/
def termsList : List (Unit ⊕ (Unit ⊕ Rest)) :=
  [.inr (.inr .d)]

theorem listsTerms : ListsTerms (Sum.elim (programme Φf) (programme (union Φa Φb))) termsList :=
  ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun
    | .inl () => fun h => absurd rfl h
    | .inr (.inl ()) => fun h => absurd rfl h
    | .inr (.inr .eb) => fun h => absurd rfl h
    | .inr (.inr .d) => fun _ => List.mem_singleton_self _⟩

/-- `Φf ⊥ Φa ⊎ Φb` holds for ⊥1 in both readings. -/
theorem orthogonal_one_left (r : Reading) : Orthogonal r .one allColours Φf (union Φa Φb) :=
  orthogonal_one_of_oneClass r allColours_opClosed hS unionDirect direct_maximal.oneClass

/-- `Φf ⊥ Φa ⊎ Φb` holds for ⊥R in both readings: its one entry is the roots `[d]`. -/
theorem orthogonal_roots_left (r : Reading) :
    Orthogonal r .roots allColours Φf (union Φa Φb) := by
  cases r with
  | entries =>
      exact orthogonal_roots_entries_of allColours_opClosed hS unionDirect resolventsAre_direct
        termsList listsTerms (Clause.Variant.refl _)
  | counts =>
      exact orthogonal_roots_counts_of allColours_opClosed hS unionDirect direct_maximal.oneClass
        resolventsAre_direct termsList listsTerms (Clause.Variant.refl _)

/-! ## The staged side -/

/-- `Φf ⊎ Φa` is `Ψ`. -/
def fa : Correspondence (programme (union Φf Φa)) Ψ all .maximal :=
  Correspondence.reindex (Sum.elim (fun _ => .ce) (fun _ => .ca))
    (fun | .ce => .inl () | .ca => .inr ())
    (fun | .inl () => rfl | .inr () => rfl)
    (fun i => by cases i <;> rfl)
    (fun | .inl () => rfl | .inr () => rfl)
    all .maximal

/-- `Ex(Φf ⊎ Φa) ⊎ Φb` is the staged programme `S` of `Examples/Staging/Eligibility`. -/
noncomputable def stagedS :
    Correspondence (programme (union (ex (union Φf Φa) allColours) Φb)) (S all .maximal) all
      .maximal :=
  (exUnionCorrespondence allColours_opClosed rfl programme_Φb hS all .maximal).trans
    (stagedCorrespondence fa Ψ' all .maximal)

theorem accepted_staged_eb :
    (Interaction.single (.inl .eb : Rest ⊕ _)).Accepted (S all .maximal) all .maximal :=
  staged_maximal.accepted _ (by simp)

theorem accepted_staged_d :
    (Interaction.single (.inl .d : Rest ⊕ _)).Accepted (S all .maximal) all .maximal :=
  staged_maximal.accepted _ (by simp)

/-- The staged programme has more than one class. -/
theorem not_oneClass_staged : ¬ Execution.OneClass (S all .maximal) all .maximal := by
  rintro ⟨δ, -, hall⟩
  have h := (hall _ accepted_staged_eb).symm.trans (hall _ accepted_staged_d)
  rw [Interaction.isomorphic_single_iff] at h
  cases h

/-- The staged programme has more than one entry: `[−e(b)]` is not a variant of `[d]`. -/
theorem not_oneResolvent_staged : ¬ Execution.OneResolvent (S all .maximal) all .maximal := by
  rintro ⟨δ, -, hall⟩
  have h := (hall _ accepted_staged_eb).trans (hall _ accepted_staged_d).symm
  rw [resolvent_staged_eb, resolvent_staged_d] at h
  have hn := h.noLiteral fun x hx => by
    rw [List.mem_singleton] at hx
    subst hx
    rfl
  exact absurd (hn _ (List.mem_singleton_self _)) nofun

/-- `Ex(Φf ⊎ Φa) ⊥ Φb` fails for ⊥1 in both readings. -/
theorem not_orthogonal_one_right (r : Reading) :
    ¬ Orthogonal r .one allColours (ex (union Φf Φa) allColours) Φb :=
  not_orthogonal_one_of r allColours_opClosed hS stagedS not_oneClass_staged
    not_oneResolvent_staged

/-- `Ex(Φf ⊎ Φa) ⊥ Φb` fails for ⊥R in both readings. -/
theorem not_orthogonal_roots_right (r : Reading) :
    ¬ Orthogonal r .roots allColours (ex (union Φf Φa) allColours) Φb := fun h =>
  not_orthogonal_one_right r h.one_of_roots

/-! ## Corollary 5.22 and §69.46 -/

theorem noSharedVariables_ab : NoSharedVariables Φa Φb allColours :=
  noSharedVariables_of_ground (ground_Φa.union ground_Φb) _

/-- No ray of `Φa` is dual to a ray of `Φb`: the premise of §69.46, read over `Φa ⊎ Φb`. -/
theorem noSharedRays_ab (C : Colour Sym → Prop) : NoSharedRays Φa Φb C :=
  NoLinkAcross.noSharedRays (noLinkAcross_of_isolated (by
    rintro ⟨⟩ r hr i' r' hr'
    cases i' <;> revert r r' <;> decide))

/-- **ES2022's Corollary 5.22 fails for ⊥1** (F12), in both readings, for selections closed under
`op`. -/
theorem not_corollary522_one (r : Reading) : ¬ Corollary522.{0, 0} Sym .opClosed r .one :=
  fun h => not_orthogonal_one_right r
    ((h Unit Unit Rest Φf Φa Φb allColours allColours_opClosed noSharedVariables_ab).mp
      (orthogonal_one_left r))

/-- **ES2022's Corollary 5.22 fails for ⊥R** (F12), in both readings. -/
theorem not_corollary522_roots (r : Reading) : ¬ Corollary522.{0, 0} Sym .opClosed r .roots :=
  fun h => not_orthogonal_roots_right r
    ((h Unit Unit Rest Φf Φa Φb allColours allColours_opClosed noSharedVariables_ab).mp
      (orthogonal_roots_left r))

/-- **The thesis's §69.46 fails for ⊥1**, in both readings, counts included. -/
theorem not_corollary6946_one (r : Reading) : ¬ Corollary6946.{0, 0} Sym .opClosed r .one :=
  fun h => not_orthogonal_one_right r
    ((h Unit Unit Rest Φf Φa Φb allColours allColours_opClosed (noSharedRays_ab _)).mp
      (orthogonal_one_left r))

/-- **The thesis's §69.46 fails for ⊥R**, in both readings, counts included. -/
theorem not_corollary6946_roots (r : Reading) : ¬ Corollary6946.{0, 0} Sym .opClosed r .roots :=
  fun h => not_orthogonal_roots_right r
    ((h Unit Unit Rest Φf Φa Φb allColours allColours_opClosed (noSharedRays_ab _)).mp
      (orthogonal_roots_left r))

/-! ## ⊥R with the roots as printed -/

/-- `Φf = [−c(X), +e(X)]` has a variable, but its translated programme has no term. -/
theorem groundTerms_Φf : GroundTerms (programme Φf) :=
  groundTerms_of_terms_eq_nil fun _ => rfl

/-- `Φf ⊥ Φa ⊎ Φb` holds for ⊥R as printed, in both readings. -/
theorem orthogonal_printedRoots_left (r : Reading) :
    Orthogonal r .printedRoots allColours Φf (union Φa Φb) :=
  (orthogonal_printedRoots_iff_roots groundTerms_Φf (ground_Φa.union ground_Φb).groundTerms).mpr
    (orthogonal_roots_left r)

/-- `Ex(Φf ⊎ Φa) ⊥ Φb` fails for ⊥R as printed, in both readings. -/
theorem not_orthogonal_printedRoots_right (r : Reading) :
    ¬ Orthogonal r .printedRoots allColours (ex (union Φf Φa) allColours) Φb := fun h =>
  not_orthogonal_roots_right r
    ((orthogonal_printedRoots_iff_roots
      (groundTerms_ex (groundTerms_union groundTerms_Φf ground_Φa.groundTerms) allColours)
      ground_Φb.groundTerms).mp h)

/-- **ES2022's Corollary 5.22 fails for ⊥R as printed**, in both readings. -/
theorem not_corollary522_printedRoots (r : Reading) :
    ¬ Corollary522.{0, 0} Sym .opClosed r .printedRoots :=
  fun h => not_orthogonal_printedRoots_right r
    ((h Unit Unit Rest Φf Φa Φb allColours allColours_opClosed noSharedVariables_ab).mp
      (orthogonal_printedRoots_left r))

/-- **The thesis's §69.46 fails for ⊥R as printed**, in both readings, counts included. -/
theorem not_corollary6946_printedRoots (r : Reading) :
    ¬ Corollary6946.{0, 0} Sym .opClosed r .printedRoots :=
  fun h => not_orthogonal_printedRoots_right r
    ((h Unit Unit Rest Φf Φa Φb allColours allColours_opClosed (noSharedRays_ab _)).mp
      (orthogonal_printedRoots_left r))

end Adjunction

end ES2022

end TranscendentalSyntax
