import TranscendentalSyntax.Staging.Classification
import TranscendentalSyntax.Staging.Completeness
import TranscendentalSyntax.Staging.Conditions
import TranscendentalSyntax.Staging.Expansion
import TranscendentalSyntax.Staging.FiniteCase
import TranscendentalSyntax.Staging.Instantiation
import TranscendentalSyntax.Staging.Rigidity
import TranscendentalSyntax.Staging.Staging
import TranscendentalSyntax.Examples.Tools.Classes
import TranscendentalSyntax.Examples.Staging.Competition
import TranscendentalSyntax.Examples.Staging.DropOut
import TranscendentalSyntax.Examples.Staging.Eligibility
import TranscendentalSyntax.Examples.Tools.Listing
import TranscendentalSyntax.Examples.Staging.WitnessSymmetry
import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Execution.Degree
import TranscendentalSyntax.Execution.Execution
import TranscendentalSyntax.Execution.Invariance
import TranscendentalSyntax.Execution.Maximality
import TranscendentalSyntax.Execution.Readings
import TranscendentalSyntax.Interactions.Interaction
import TranscendentalSyntax.Interactions.Invariance
import TranscendentalSyntax.Interactions.Literals
import TranscendentalSyntax.Interactions.Occurrences
import TranscendentalSyntax.Interactions.Solvability
import TranscendentalSyntax.Interactions.Transfer
import TranscendentalSyntax.Interactions.Variants
import TranscendentalSyntax.Terms.Unification.FiniteUnification
import TranscendentalSyntax.Terms.Term

/-!
# Irredundance: the conditions in the rows of the table

Every symbol is selected and the completion is structural maximality, the paper's saturation. The
first part `Ψ` and the rest `Ψ'` are compared through the direct programme `Staging.direct Ψ' Ψ`
(the paper's union, with classes `U`) and the staged programme `Staging.staged Ψ' Ψ
(Execution.rep Ψ all .maximal)` (the paper's `Ψ' ⊎ Ex(Ψ)`, with classes `S`). The conditions are
those of `Staging/Conditions.lean`: (Sep) is `Separated`, (L1) `KeepsPartners`, (L2)
`FindsPartners` and (Rig) `Rigid`; (H2) is `InPieces` (`Staging/Instantiation.lean`). For each
row, this module proves which conditions hold and which fail, and that the conclusion fails. The
executions of rows 1 to 4 and 7 are computed in `Examples/Staging/Competition.lean`,
`Examples/Staging/DropOut.lean`, `Examples/Staging/Eligibility.lean` and `Examples/Staging/WitnessSymmetry.lean`, whose
programmes are used here; those of rows 5 and 6 here.

* **Row 1, (Sep) fails, on counts** (`SeparatedFailsOnCounts`): `Ψ = Ψ' = [+c] + [−c]`. (Sep)
  fails: `+c` is complementary to the `−c` of `Ψ` and to that of `Ψ'`. (L1) holds since the one
  class of `Ψ` has the empty resolvent, (L2) since every literal of `Ψ'` has a complementary literal
  in `Ψ'`, and (Rig) since `Ψ` has finitely many classes. The two executions have the same
  resolvents and not the same counts.
* **Row 2, (Sep) fails, on sets** (`SeparatedFailsOnSets`): `Ψ = [+c, d] + [−c]` and
  `Ψ' = [−c, a] + [+c]`. The conditions are as in row 1, the one class of `Ψ` having the resolvent
  `[d]`. The empty clause is the resolvent of a class of `U` and of no class of `S`.
* **Row 3, (L2) fails by drop-out** (`FindsPartnersFailsByDropOut`): `Ψ = K + G`, with
  `K = [−c, +c, +c, +e]` and `G = [+b, +b']`, and `Ψ' = [−e]`. (Sep) holds: the literals of `Ψ`
  with a complementary literal in `Ψ` are those of `c`. (L1) holds: `K` is the clause of no instance
  of an accepted interaction over `Ψ`, and no literal of `G` is complementary to `−e`. (L2) fails at
  `−e`, which is complementary to `+e` in `K`, to no literal of `Ψ'`, and to no literal of the
  resolvent `G` of the one class of `Ψ`. (Rig) holds since `Ψ` has finitely many classes. (H2) fails
  at `K`. `[−e]` is the resolvent of a class of `S` and of no class of `U`.
* **Row 4, (L1) and (L2) fail by instantiation** (`BothFailByInstantiation`):
  `Ψ = [−c(X), +e(X)] + [+c(a)]` and `Ψ' = [−e(b)] + [d]`, the programmes of
  `Examples/Staging/Eligibility.lean`. (Sep) holds. (L1) fails: in the one class of `Ψ`, the unlinked
  `+e(X)` is complementary to `−e(b)`, but the item at its place in the resolvent is `+e(a)`,
  complementary to no literal of `Ψ'`. (L2) fails at `−e(b)`: it has the complementary literal
  `+e(X)` in `Ψ`, none in `Ψ'`, and none in the resolvent `[+e(a)]`. (Rig) holds: `Ψ` has one
  class. `[+e(a)]` is the resolvent of a class of `S` and of no class of `U`.
* **Row 5, only (L1) fails** (`KeepsPartnersFails`): `Ψ = [−c(X), +e(X)] + [+c(a)] + [+e(b)]` and
  `Ψ' = [−e(b)] + [d]`. (Sep) holds. (L1) fails: in the class where `−c(X)` is linked to `+c(a)`,
  the unlinked `+e(X)` is complementary to `−e(b)`, but the item at its place in the resolvent is
  `+e(a)`, complementary to no literal of `Ψ'`. (L2) holds: the clause `[+e(b)]` is a class by
  itself, whose resolvent `[+e(b)]` is complementary to `−e(b)`. (Rig) holds: `Ψ` has two classes.
  `[+e(a)]` is the resolvent of a class of `S` and of no class of `U`.
* **Row 6, only (L2) fails** (`FindsPartnersFails`): `Ψ = [−c(X), +e(X)] + [+c(a)]` and
  `Ψ' = [−e(b)] + [−e(a)] + [d]`. (Sep) holds, and (L1) holds: every literal of the resolvent of a
  class of `Ψ` is `+e(a)` (`FindsPartnersFails.resolvent_literal`), complementary to `−e(a)`. (L2)
  fails at `−e(b)`: it has the complementary literal `+e(X)` in `Ψ`, none in `Ψ'`, and none in the
  resolvents. (Rig) holds: `Ψ` has one class. `[−e(b)]` is the resolvent of a class of `S` and of
  no class of `U`.
* **Row 7, (Rig) fails, on counts** (`RigidFails`): `Ψ = [+b, −b, +e]` and
  `Ψ' = [−e, a] + [−e, d]`, the programmes of `Examples/Staging/WitnessSymmetry.lean`. (Sep) holds: the
  literals of `Ψ` with a complementary literal in `Ψ` are `+b` and `−b`. `Ψ` has no variables, and
  (H2) holds through the loop `C₁`, so (L1) and (L2) hold (Propositions 4.15 and 4.16,
  `Ground.keepsPartners_findsPartners`). `[a, d]` is the resolvent of exactly one class of `U` and
  of exactly two classes of `S` (`Examples/Staging/WitnessSymmetry.lean`, read as counts by
  `Execution.ListsClasses.exactlyWith`), so the two executions do not have the same counts, and
  (Rig) fails by Corollary 4.8, item 3 (`sameCounts_maximal`). Proposition 4.21 on counts then
  gives the witness symmetry (`RigidFails.symmetry`, by `exists_symmetry_of_not_sameCounts`): a
  class of `Ψ` that occurs in a staged class has a self-isomorphism that moves the instance of an
  unlinked occurrence, and is not a tree, and `Ψ` and `U` have infinitely many classes.

Each row ends with its summary, `row`. In rows 5 and 6 the common step is the value of `X`
(`unifier_slot_clauseCE`): in an accepted interaction over a programme in which `−c(X)` has
complementary literals, all with argument `a`, the literal `−c(X)` of each instance of
`[−c(X), +e(X)]` is linked, and the unifier sends that instance's `X` to `a`. So the item that the
unlinked `+e(X)` shows in a resolvent is `+e(a)`. (Rig) holds in rows 1 to 6 because the first
stage has finitely many classes (`Rigid.of_finiteClasses`, Proposition 4.12).

Sources. The paper's Proposition 4.20 (`prop:irredundance`): "none of (Sep), (L1) and (L2) can be
dropped from (1) while the other two are kept, and (Rig) cannot be dropped from (3). Table
`tab:irredundance` gives, for each condition, a bracketing in which it fails, the others hold, and
the conclusion fails." The table's caption: "In each row the conditions not named hold. The drop-out
row also fails (H2) […]. In the last row (L2) holds through the class `C₁`, whose exposed `+e` is a
partner of `−e`." Its rows have the entries: `U = [ ]`, 4 classes, and `S = [ ]`, 2 classes;
`U = {[ ], [d], [a], [d, a]}` and `S = {[d], [a]}`; `U = {G}` and `S = {[−e], G}`; `U = {[d]}` and
`S = {[+e(a)], [−e(b)], [d]}`; `U = {[ ], [d]}` and `S = {[ ], [+e(a)], [d]}`; `U = {[ ], [d]}` and
`S = {[ ], [−e(b)], [d]}`; `U`: `[a, d]` once, `[a, a, d]` once, and `S`: `[a, d]` twice,
`[a, a, d]` three times. The paragraph after the table: "In the row where only (L1) fails, the added
star `[+e(b)]` is a class of `Ψ` by itself and keeps `−e(b)` eligible, so (L2) holds; but the
template `+e(X)` is dual to `−e(b)` while its exposed value `+e(a)` is dual to no ray of `Ψ'`. In
the row where only (L2) fails, `+e(a)` is dual to `−e(a)`, so (L1) holds, but no exposed value is
dual to `−e(b)`." In the paper's appendix on Lean declarations, item F14 is rows 2, 5 and 6: "the
conditions hold and fail as the row says, and the row's differing entry is an entry of one side and
not of the other"; item F10 gives rows 1 and 3 through the triples `𝒜'` and `ℬ`. Of rows 5 and 6
only the differing entry is computed here. The entries of rows 1 to 4 are computed in
`Examples/Staging/Competition.lean`, `Examples/Staging/DropOut.lean` and `Examples/Staging/Eligibility.lean`; of row 7 only
the counts of `[a, d]` are, in `Examples/Staging/WitnessSymmetry.lean`, and not those of `[a, a, d]`. The
paper's nullary colours are literals with the argument `nil` (`Examples.lit`).
-/

namespace TranscendentalSyntax

namespace Examples

namespace Irredundance

open Interaction Staging FiniteUnification

/-! ## Literals with arguments -/

/-- `−c(X)` -/
def minusCX : Literal Sym := ⟨.neg, .c, .var 0⟩

/-- `+e(X)` -/
def plusEX : Literal Sym := ⟨.pos, .e, .var 0⟩

/-- `+c(a)` -/
def plusCA : Literal Sym := ⟨.pos, .c, .symbol .a⟩

/-- `+e(a)` -/
def plusEA : Literal Sym := ⟨.pos, .e, .symbol .a⟩

/-- `+e(b)` -/
def plusEB : Literal Sym := ⟨.pos, .e, .symbol .b⟩

/-- `−e(a)` -/
def minusEA : Literal Sym := ⟨.neg, .e, .symbol .a⟩

/-- `−e(b)` -/
def minusEB : Literal Sym := ⟨.neg, .e, .symbol .b⟩

/-- The clause `[−c(X), +e(X)]`. -/
def clauseCE : Clause Sym := [.literal minusCX, .literal plusEX]

theorem minusCX_plusCA : minusCX.Complementary plusCA :=
  ⟨(fun h => nomatch h), rfl, fun _ => .symbol .a, Term.var, rfl⟩

theorem plusEX_minusEB : plusEX.Complementary minusEB :=
  ⟨(fun h => nomatch h), rfl, fun _ => .symbol .b, Term.var, rfl⟩

theorem plusEB_minusEB : plusEB.Complementary minusEB :=
  ⟨(fun h => nomatch h), rfl, Term.var, Term.var, rfl⟩

theorem plusEA_minusEA : plusEA.Complementary minusEA :=
  ⟨(fun h => nomatch h), rfl, Term.var, Term.var, rfl⟩

/-- `+e(a)` is not complementary to `−e(b)`. -/
theorem not_plusEA_minusEB : ¬ plusEA.Complementary minusEB := by
  rintro ⟨-, -, ρ, τ, h⟩
  exact nomatch h

/-- The instance of `+e(X)` that sends `X` to `a` is `+e(a)`. -/
theorem plusEX_subst {σ : Nat → Term Sym} (h : σ 0 = .symbol .a) : plusEX.subst σ = plusEA := by
  simp [plusEX, plusEA, Literal.subst, h]

/-! ## General steps -/

section Resolvents

variable {Symbol : Type} [DecidableEq Symbol] {ι : Type} {P : ι → Clause Symbol}

/-- Each literal of a resolvent is the instance, under the unifier, of the literal at the unlinked
occurrence at the same place. -/
private theorem exists_unlinked_of_resolvent {δ : Interaction ι} {p : Nat} {b : Literal Symbol}
    (h : (δ.resolvent P)[p]? = some (.literal b)) :
    ∃ u, (δ.unlinked P)[p]? = some u ∧ ∃ b', δ.literal P u = some b' ∧
      b = b'.subst fun y => (δ.unifier P).getD Term.var (slot u.inst y) := by
  unfold resolvent at h
  rw [getElem?_resolventWith] at h
  obtain ⟨u, hu, hw⟩ := Option.bind_eq_some_iff.1 h
  unfold itemWith at hw
  obtain ⟨x, hx, hxb⟩ := Option.map_eq_some_iff.1 hw
  clear hw
  rw [Item.rename_subst] at hxb
  obtain ⟨b', rfl, rfl⟩ := Item.subst_eq_literal hxb
  exact ⟨u, hu, b', literal_eq_some.2 hx, rfl⟩

end Resolvents

section General

variable {ι : Type} {P : ι → Clause Sym}

/-- **The value of `X`.** In an accepted interaction over a programme in which `−c(X)` has a
complementary literal and every complementary literal has argument `a`, the unifier sends the
variable `X` of each instance of `[−c(X), +e(X)]` to `a`: the literal `−c(X)` is required, so
linked, and its link gives the equation `X = a`. -/
theorem unifier_slot_clauseCE {δ : Interaction ι} (hδ : δ.Accepted P all .maximal) {n : Nat}
    {i : ι} (hn : δ.instances[n]? = some i) (hi : P i = clauseCE)
    (hpartner : HasPartner P minusCX)
    (harg : ∀ j (k : Nat) y, (P j)[k]? = some (.literal y) → minusCX.Complementary y →
      y.arg = .symbol .a) :
    (δ.unifier P).getD Term.var (slot n 0) = .symbol .a := by
  have hlit : δ.literal P ⟨n, 0⟩ = some minusCX :=
    literal_eq_some.2 (item_eq_some.2 ⟨i, hn, by rw [hi]; rfl⟩)
  obtain ⟨o', hlink⟩ := hδ.complete.exists_linked hlit ⟨trivial, hpartner⟩
  obtain ⟨x, y, hx, hy, -, hxy⟩ := hδ.admissible.linked hlink
  rw [hlit] at hx
  cases hx
  obtain ⟨j, -, hj⟩ := item_eq_some.1 (literal_eq_some.1 hy)
  have hya := harg j o'.pos y hj hxy
  obtain ⟨μ, hμ⟩ := solvable_iff_unifier.1 hδ.solvable
  have h₁ : δ.argument P ⟨n, 0⟩ = some (.var (slot n 0)) :=
    argument_eq_some.2 ⟨minusCX, hlit, rfl⟩
  have h₂ : δ.argument P o' = some (.symbol .a) :=
    argument_eq_some.2 ⟨y, hy, by rw [hya]; rfl⟩
  have := hlink.subst_eq h₁ h₂ (unifier_principal hμ).1
  rw [hμ]
  exact this

/-- In an accepted interaction, the literal at an unlinked occurrence has no complementary
literal in the programme. -/
private theorem not_hasPartner_of_unlinked {δ : Interaction ι}
    (hδ : δ.Accepted P all .maximal) {u : Occurrence} (hu : u ∈ δ.unlinked P) {b : Literal Sym}
    (hb : δ.literal P u = some b) : ¬ HasPartner P b :=
  fun hp => (mem_unlinked.1 hu).2 (hδ.complete u b hb ⟨trivial, hp⟩)

/-- A one-item clause whose item no substitution changes is ground. -/
private theorem ground_singleton {x : Item Sym} (hx : ∀ ρ : Nat → Term Sym, x.subst ρ = x) :
    Clause.Ground [x] := fun y hy ρ => by
  rw [List.mem_singleton] at hy
  subst hy
  exact hx ρ

/-- A single instance of a one-item clause holding a literal is accepted when no literal of the
programme is complementary to that literal. -/
private theorem single_accepted_of {i : ι} {b : Literal Sym} (hi : P i = [.literal b])
    (hb : ¬ HasPartner P b) : (single i).Accepted P all .maximal :=
  single_accepted fun k a hk hreq => by
    rw [hi] at hk
    rcases k with _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq] at hk
      subst hk
      exact hb hreq.2
    · simp at hk

/-- The resolvent of the single instance of `[ℓ]`, for a literal `ℓ` that no substitution
changes, is `[ℓ]`. -/
private theorem resolvent_single {i : ι} {b : Literal Sym} (hi : P i = [.literal b])
    (hb : ∀ ρ : Nat → Term Sym, b.subst ρ = b) :
    (single i).resolvent P = [.literal b] := by
  have hg : (P i).Ground := by
    rw [hi]
    exact ground_singleton fun ρ => by simp [Item.subst, hb]
  rw [resolvent_single_of_ground hg, hi]

/-- An execution has a class with resolvent `[ℓ]` when the single instance of a clause `[ℓ]` is
accepted, for a literal `ℓ` that no substitution changes. -/
private theorem exists_class_single {i : ι} {b : Literal Sym} (hi : P i = [.literal b])
    (hb : ∀ ρ : Nat → Term Sym, b.subst ρ = b) (hp : ¬ HasPartner P b) :
    ∃ κ : Execution P all .maximal,
      Clause.Variant (Execution.resolvent P all .maximal κ) [.literal b] := by
  have hacc := single_accepted_of hi hp
  refine ⟨Execution.mk P all .maximal _ hacc, ?_⟩
  have := Execution.resolvent_mk_variant hacc
  rwa [resolvent_single hi hb] at this

/-- The representative of the class of an accepted interaction whose resolvent is `[ℓ]`, for a
literal `ℓ` that no substitution changes, has resolvent `[ℓ]`. -/
private theorem resolvent_rep_of {δ : Interaction ι} (hδ : δ.Accepted P all .maximal)
    {b : Literal Sym} (hb : ∀ ρ : Nat → Term Sym, b.subst ρ = b)
    (hres : δ.resolvent P = [.literal b]) :
    (Execution.rep P all .maximal (Execution.mk P all .maximal δ hδ)).resolvent P =
      [.literal b] := by
  have := Execution.resolvent_mk_variant hδ
  rw [hres] at this
  exact Clause.eq_of_variant_singleton (ground_singleton fun ρ => by simp [Item.subst, hb]) this

/-- No resolvent of a class of an execution is a variant of `[ℓ]` when every literal at an
occurrence of the programme with an instance `ℓ` has a complementary literal in the programme. -/
private theorem not_variant_of_required {b : Literal Sym}
    (hb : ∀ ρ : Nat → Term Sym, b.subst ρ = b)
    (hreq : ∀ i (k : Nat) y (σ : Nat → Term Sym), (P i)[k]? = some (.literal y) →
      b = y.subst σ → HasPartner P y)
    (κ : Execution P all .maximal) :
    ¬ Clause.Variant (Execution.resolvent P all .maximal κ) [.literal b] := by
  intro hv
  have hR := Clause.eq_of_variant_singleton (ground_singleton fun ρ => by simp [Item.subst, hb]) hv
  have h0 : ((Execution.rep P all .maximal κ).resolvent P)[0]? = some (.literal b) := by
    show (Execution.resolvent P all .maximal κ)[0]? = _
    rw [hR]
    rfl
  obtain ⟨u, hu, y, hy, hby⟩ := exists_unlinked_of_resolvent h0
  obtain ⟨i, -, hi⟩ := item_eq_some.1 (literal_eq_some.1 hy)
  exact not_hasPartner_of_unlinked (Execution.rep_accepted P all .maximal κ)
    (List.mem_of_getElem? hu) hy (hreq i u.pos y _ hi hby)

/-- The representative of each class has, up to variants, the resolvent of the interaction that
a listing gives for that class. -/
private theorem resolvent_rep_variant {K : Type} (L : Execution.Listing P all .maximal K)
    (κ : Execution P all .maximal) :
    Clause.Variant ((Execution.rep P all .maximal κ).resolvent P)
      ((L.classes (L.classOf κ)).resolvent P) := by
  have h := L.resolvent_mkClass (L.classOf κ)
  rw [L.mkClass_classOf] at h
  exact h

end General

/-! ## Row 1: (Sep) fails, on counts -/

namespace SeparatedFailsOnCounts

/-- `Ψ = [+c] + [−c]`, executed first. -/
abbrev Ψ : Pair.Idx → Clause Sym := Pair.P

/-- `Ψ' = [+c] + [−c]`, the rest. -/
abbrev Ψ' : Pair.Idx → Clause Sym := Pair.P

theorem hasPartner_pos : HasPartner Pair.P (lit .pos .c) :=
  ⟨.y, 0, lit .neg .c, rfl, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩

theorem hasPartner_neg : HasPartner Pair.P (lit .neg .c) :=
  ⟨.x, 0, lit .pos .c, rfl, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩

/-- **(Sep) fails**: `+c` in `Ψ` is complementary to `−c` in `Ψ` and to `−c` in `Ψ'`. -/
theorem not_separated : ¬ Separated Ψ' Ψ all :=
  fun h => h .x 0 (lit .pos .c) rfl trivial hasPartner_pos hasPartner_pos

/-- The resolvent of each class of `Ψ` is empty. -/
theorem resolvent_rep (κ : Execution Ψ all .maximal) :
    (Execution.rep Ψ all .maximal κ).resolvent Ψ = [] := by
  have h := resolvent_rep_variant Pair.listing κ
  have h' : (Pair.listing.classes (Pair.listing.classOf κ)).resolvent Pair.P = [] := Pair.resolvent
  rw [h'] at h
  exact List.eq_nil_of_length_eq_zero h.length_eq

/-- **(L1) holds**: the resolvents of the classes of `Ψ` have no literal. -/
theorem keepsPartners : KeepsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all := by
  intro κ p u r a _ _ ha
  rw [resolvent_rep κ] at ha
  simp at ha

/-- **(L2) holds**: every literal of `Ψ'` is complementary to a literal of `Ψ'`. -/
theorem findsPartners : FindsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all := by
  intro j p s hs _ hno _
  refine absurd ?_ hno
  cases j <;> rcases p with _ | p <;> simp [Pair.P, pos, neg] at hs <;> subst hs
  · exact hasPartner_pos
  · exact hasPartner_neg

/-- **(Rig) holds**: `Ψ` has one class. -/
theorem rigid : Rigid Ψ' Ψ (Execution.rep Ψ all .maximal) all .maximal :=
  Rigid.of_finiteClasses (Pair.listing.finiteClasses [()] fun _ => List.mem_singleton_self _)

/-- **Row 1 of Table `tab:irredundance`.** (Sep) fails, (L1), (L2) and (Rig) hold, and the direct
and the staged execution have the same resolvents but not the same counts
(`Competition.OnCounts.sameResolvents`, `Competition.OnCounts.not_sameCounts`). -/
theorem row :
    ¬ Separated Ψ' Ψ all ∧ KeepsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all ∧
      FindsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all ∧
      Rigid Ψ' Ψ (Execution.rep Ψ all .maximal) all .maximal ∧
      Execution.SameResolvents (direct Ψ' Ψ) all .maximal
        (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal ∧
      ¬ Execution.SameCounts (direct Ψ' Ψ) all .maximal
        (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal :=
  ⟨not_separated, keepsPartners, findsPartners, rigid, Competition.OnCounts.sameResolvents,
    Competition.OnCounts.not_sameCounts⟩

end SeparatedFailsOnCounts

/-! ## Row 2: (Sep) fails, on sets -/

namespace SeparatedFailsOnSets

/-- `Ψ = [+c, d] + [−c]`, executed first. -/
abbrev Ψ : Competition.OnSets.First.Idx → Clause Sym := Competition.OnSets.First.P

/-- `Ψ' = [−c, a] + [+c]`, the rest. -/
abbrev Ψ' : Competition.OnSets.Staged.Idx → Clause Sym := Competition.OnSets.Staged.P'

/-- **(Sep) fails**: `+c` in `Ψ` is complementary to `−c` in `Ψ` and to `−c` in `Ψ'`. -/
theorem not_separated : ¬ Separated Ψ' Ψ all :=
  fun h => h .pd 0 (lit .pos .c) rfl trivial
    ⟨.n, 0, lit .neg .c, rfl, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩
    ⟨.na, 0, lit .neg .c, rfl, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩

/-- The resolvent of each class of `Ψ` is `[d]`. -/
theorem resolvent_rep (κ : Execution Ψ all .maximal) :
    (Execution.rep Ψ all .maximal κ).resolvent Ψ = [const .d] := by
  have h := resolvent_rep_variant Competition.OnSets.First.listing κ
  have h' : (Competition.OnSets.First.listing.classes
      (Competition.OnSets.First.listing.classOf κ)).resolvent Competition.OnSets.First.P =
      [const .d] :=
    Competition.OnSets.First.resolvent
  rw [h'] at h
  exact Clause.eq_of_variant_singleton (ground_singleton fun _ => rfl) h

/-- **(L1) holds**: the resolvents of the classes of `Ψ` have no literal. -/
theorem keepsPartners : KeepsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all := by
  intro κ p u r a _ _ ha
  rw [resolvent_rep κ] at ha
  rcases p with _ | p <;> simp [const] at ha

/-- **(L2) holds**: every literal of `Ψ'` is complementary to a literal of `Ψ'`. -/
theorem findsPartners : FindsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all := by
  intro j p s hs _ hno _
  refine absurd ?_ hno
  cases j <;> rcases p with _ | _ | p <;>
    simp [Competition.OnSets.Staged.P', pos, neg, const] at hs <;> subst hs
  · exact ⟨.p, 0, lit .pos .c, rfl, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩
  · exact ⟨.na, 0, lit .neg .c, rfl, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩

/-- **(Rig) holds**: `Ψ` has one class. -/
theorem rigid : Rigid Ψ' Ψ (Execution.rep Ψ all .maximal) all .maximal :=
  Rigid.of_finiteClasses
    (Competition.OnSets.First.listing.finiteClasses [()] fun _ => List.mem_singleton_self _)

/-- **The empty clause is the resolvent of a class of the direct execution**: the one linking the
`+c` of `Ψ'` to the `−c` of `Ψ`. -/
theorem direct_has :
    ∃ κ : Execution (direct Ψ' Ψ) all .maximal,
      Clause.Variant (Execution.resolvent _ all .maximal κ) [] := by
  have hacc := Competition.OnSets.Union.listing.accepted .pn
  have hδ := Competition.OnSets.direct.accepted_invFun _ hacc
  refine ⟨Execution.mk _ all .maximal _ hδ, ?_⟩
  have h₁ := Execution.resolvent_mk_variant hδ
  have h₂ := Competition.OnSets.direct.resolvent_invFun _ hacc
  have h₃ : (Competition.OnSets.Union.listing.classes .pn).resolvent
      Competition.OnSets.Union.P = [] :=
    Competition.OnSets.Union.resolvent .pn
  rw [h₃] at h₂
  exact h₁.trans h₂

/-- **The empty clause is the resolvent of no class of the staged execution**, whose resolvents
are `[d]` and `[a]`. -/
theorem staged_lacks (κ : Execution (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal) :
    ¬ Clause.Variant (Execution.resolvent _ all .maximal κ) [] := by
  intro hv
  obtain ⟨r, hr, hv'⟩ := (Competition.OnSets.Staged.staged.resolventsAre
    Competition.OnSets.Staged.resolventsAre).1 _ (Execution.rep_accepted _ all .maximal κ)
  have hlen := (hv.symm.trans hv').length_eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp at hlen

/-- **Row 2 of Table `tab:irredundance`.** (Sep) fails, (L1), (L2) and (Rig) hold, and the empty
clause is the resolvent of a class of the direct execution and of no class of the staged one. -/
theorem row :
    ¬ Separated Ψ' Ψ all ∧ KeepsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all ∧
      FindsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all ∧
      Rigid Ψ' Ψ (Execution.rep Ψ all .maximal) all .maximal ∧
      (∃ κ : Execution (direct Ψ' Ψ) all .maximal,
        Clause.Variant (Execution.resolvent _ all .maximal κ) []) ∧
      ∀ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal,
        ¬ Clause.Variant (Execution.resolvent _ all .maximal κ) [] :=
  ⟨not_separated, keepsPartners, findsPartners, rigid, direct_has, staged_lacks⟩

end SeparatedFailsOnSets

/-! ## Row 3: (L2) fails, by drop-out -/

namespace FindsPartnersFailsByDropOut

/-- `Ψ = K + G`, executed first. -/
abbrev Ψ : DropOut.First.Idx → Clause Sym := DropOut.First.P

/-- `Ψ' = [−e]`, the rest. -/
abbrev Ψ' : Unit → Clause Sym := fun _ => [neg .e]

/-- The literals of `Ψ'`. -/
theorem literal_Ψ' {j : Unit} {k : Nat} {y : Literal Sym}
    (h : (Ψ' j)[k]? = some (.literal y)) : y = lit .neg .e := by
  rcases k with _ | k <;> simp [neg] at h
  exact h.symm

/-- No literal of `Ψ'` is complementary to `−e`. -/
theorem not_hasPartner_Ψ'_minusE : ¬ HasPartner Ψ' (lit .neg .e) := by
  rintro ⟨j, k, y, hy, hc⟩
  rw [literal_Ψ' hy] at hc
  exact hc.1 rfl

/-- No literal of `Ψ` is complementary to `+e`: `Ψ` has no `−e`. -/
theorem not_hasPartner_Ψ_plusE : ¬ HasPartner Ψ (lit .pos .e) :=
  not_hasPartner [lit .neg .c, lit .pos .c, lit .pos .e, lit .pos .b, lit .pos .b']
    (by intro i; cases i <;> decide) (by decide)

/-- `−e` is complementary to the `+e` of `K`. -/
theorem hasPartner_Ψ_minusE : HasPartner Ψ (lit .neg .e) :=
  ⟨.k, 3, lit .pos .e, rfl, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩

/-- The literals of `G` have the symbols `b` and `b'`. -/
theorem symbol_G {k : Nat} {y : Literal Sym} (h : TripleA.G[k]? = some (.literal y)) :
    y.symbol ≠ .e := by
  rcases k with _ | _ | k <;> simp [TripleA.G, pos] at h <;> subst h <;> decide

/-- In an accepted interaction over `Ψ`, no literal has the symbol `e`: `K`, the only clause with
such a literal, is the clause of no instance (`DropOut.First.not_mem_k`). -/
theorem symbol_ne_e {δ : Interaction DropOut.First.Idx} (hδ : δ.Accepted Ψ all .maximal)
    {o : Occurrence} {y : Literal Sym} (h : δ.literal Ψ o = some y) : y.symbol ≠ .e := by
  obtain ⟨i, hi, hk⟩ := item_eq_some.1 (literal_eq_some.1 h)
  cases i
  · exact absurd (List.mem_of_getElem? hi) (DropOut.First.not_mem_k hδ)
  · exact symbol_G hk

/-- No literal of a resolvent of an accepted interaction over `Ψ` has the symbol `e`. -/
theorem resolvent_symbol_ne_e {δ : Interaction DropOut.First.Idx}
    (hδ : δ.Accepted Ψ all .maximal) {p : Nat} {b : Literal Sym}
    (h : (δ.resolvent Ψ)[p]? = some (.literal b)) : b.symbol ≠ .e := by
  obtain ⟨u, -, y, hy, rfl⟩ := exists_unlinked_of_resolvent h
  have h' := symbol_ne_e hδ hy
  exact h'

/-- No literal of the resolvent of a class of `Ψ` is complementary to `−e`. -/
theorem not_hasPartner_resolvents_minusE :
    ¬ HasPartner (fun κ => (Execution.rep Ψ all .maximal κ).resolvent Ψ) (lit .neg .e) := by
  rintro ⟨κ, k, y, hy, hc⟩
  exact resolvent_symbol_ne_e (Execution.rep_accepted Ψ all .maximal κ) hy hc.2.1.symm

/-- **(Sep) holds.** The literals of `Ψ` with a complementary literal in `Ψ` are those of `c`, and
`−e`, the only literal of `Ψ'`, is complementary to none of them. -/
theorem separated : Separated Ψ' Ψ all := by
  intro i p a ha _ hΨ hΨ'
  obtain ⟨j, k, y, hy, hc⟩ := hΨ'
  rw [literal_Ψ' hy] at hc
  cases i
  · rcases p with _ | _ | _ | _ | p <;> simp [DropOut.First.P, DropOut.K, pos, neg] at ha <;>
      subst ha
    · exact absurd (lit_complementary_iff.1 hc).2 (by decide)
    · exact absurd (lit_complementary_iff.1 hc).2 (by decide)
    · exact absurd (lit_complementary_iff.1 hc).2 (by decide)
    · exact not_hasPartner_Ψ_plusE hΨ
  · exact symbol_G ha hc.2.1

/-- **(L1) holds.** A literal at an unlinked occurrence of a class of `Ψ` is a literal of `G`,
complementary to no literal of `Ψ'`. -/
theorem keepsPartners : KeepsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all := by
  intro κ p u r a _ hr _ _ hr'
  obtain ⟨j, k, y, hy, hc⟩ := hr'
  rw [literal_Ψ' hy] at hc
  exact absurd hc.2.1 (symbol_ne_e (Execution.rep_accepted Ψ all .maximal κ) hr)

/-- **(L2) fails at `−e`**: it is complementary to the `+e` of `K`, to no literal of `Ψ'`, and to
no literal of the resolvents of the classes of `Ψ`. -/
theorem not_findsPartners : ¬ FindsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all :=
  fun h => not_hasPartner_resolvents_minusE
    (h () 0 (lit .neg .e) rfl trivial not_hasPartner_Ψ'_minusE hasPartner_Ψ_minusE)

/-- **(H2) fails at `K`**: its `+e` is complementary to `−e`, and `K` is the clause of no instance
of a class of `Ψ`. -/
theorem not_inPieces : ¬ InPieces Ψ' Ψ (Execution.rep Ψ all .maximal) all := by
  intro h
  obtain ⟨κ, hκ⟩ := h .k 3 (lit .pos .e) rfl trivial
    ⟨(), 0, lit .neg .e, rfl, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩
  exact DropOut.First.not_mem_k (Execution.rep_accepted Ψ all .maximal κ) hκ

/-- **(Rig) holds**: `Ψ` has one class. -/
theorem rigid : Rigid Ψ' Ψ (Execution.rep Ψ all .maximal) all .maximal :=
  Rigid.of_finiteClasses
    (DropOut.First.listing.finiteClasses [()] fun _ => List.mem_singleton_self _)

/-- **`[−e]` is a resolvent of the staged execution**: the clause `[−e]` of `Ψ'`, alone, is
complementary to no literal of the staged programme. -/
theorem staged_has :
    ∃ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal,
      Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal (lit .neg .e)] := by
  refine exists_class_single (P := staged Ψ' Ψ (Execution.rep Ψ all .maximal))
    (i := Sum.inl ()) rfl (fun _ => rfl) ?_
  intro hp
  rcases hasPartner_sumElim.1 hp with hp | hp
  · exact not_hasPartner_Ψ'_minusE hp
  · exact not_hasPartner_resolvents_minusE hp

/-- **`[−e]` is the resolvent of no class of the direct execution.** Its only possible source is
the literal `−e` itself, complementary to the `+e` of `K` and so linked in every class. -/
theorem direct_lacks (κ : Execution (direct Ψ' Ψ) all .maximal) :
    ¬ Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal (lit .neg .e)] := by
  refine not_variant_of_required (fun _ => rfl) ?_ κ
  intro i k y σ hy hb
  cases i with
  | inl j =>
      rw [literal_Ψ' (j := j) hy]
      exact hasPartner_sumElim.2 (Or.inr hasPartner_Ψ_minusE)
  | inr i =>
      have hy' : (Ψ i)[k]? = some (.literal y) := hy
      cases i
      · rcases k with _ | _ | _ | _ | k <;> simp [DropOut.First.P, DropOut.K, pos, neg] at hy' <;>
          subst hy'
        · exact absurd (congrArg Literal.symbol hb) (fun h => nomatch h)
        · exact absurd (congrArg Literal.sign hb) (fun h => nomatch h)
        · exact absurd (congrArg Literal.sign hb) (fun h => nomatch h)
        · exact absurd (congrArg Literal.sign hb) (fun h => nomatch h)
      · exact absurd (congrArg Literal.symbol hb).symm (symbol_G (y := y) hy')

/-- **Row 3 of Table `tab:irredundance`.** (Sep), (L1) and (Rig) hold, (L2) fails, (H2) fails,
and `[−e]` is a resolvent of the staged execution and of no class of the direct execution. -/
theorem row :
    Separated Ψ' Ψ all ∧ KeepsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all ∧
      ¬ FindsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all ∧
      Rigid Ψ' Ψ (Execution.rep Ψ all .maximal) all .maximal ∧
      ¬ InPieces Ψ' Ψ (Execution.rep Ψ all .maximal) all ∧
      (∃ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal,
        Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal (lit .neg .e)]) ∧
      ∀ κ : Execution (direct Ψ' Ψ) all .maximal,
        ¬ Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal (lit .neg .e)] :=
  ⟨separated, keepsPartners, not_findsPartners, rigid, not_inPieces, staged_has, direct_lacks⟩

end FindsPartnersFailsByDropOut

/-! ## Row 4: (L1) and (L2) fail, by instantiation -/

namespace BothFailByInstantiation

/-- `Ψ = [−c(X), +e(X)] + [+c(a)]`, the first part of `Examples/Staging/Eligibility.lean`. -/
abbrev Ψ := Eligibility.Ψ

/-- `Ψ' = [−e(b)] + [d]`, the rest of `Examples/Staging/Eligibility.lean`. -/
abbrev Ψ' := Eligibility.Ψ'

/-- The only literal of `Ψ'` is `−e(b)`. -/
theorem literal_Ψ' {j : Eligibility.Rest} {k : Nat} {y : Literal Eligibility.Sym}
    (h : (Ψ' j)[k]? = some (.literal y)) : y = Eligibility.minusEb := by
  cases j <;> rcases k with _ | k <;> simp [Ψ', Eligibility.Ψ'] at h
  exact h.symm

/-- `−e(b)` has no complementary literal in `Ψ'`. -/
theorem not_hasPartner_Ψ'_minusEb : ¬ HasPartner Ψ' Eligibility.minusEb := by
  rintro ⟨j, k, y, hy, hc⟩
  rw [literal_Ψ' hy] at hc
  exact hc.1 rfl

/-- **(Sep) holds.** The literals of `Ψ` with a complementary literal in `Ψ` are `−c(X)` and
`+c(a)`, and `−e(b)`, the only literal of `Ψ'`, is complementary to neither. -/
theorem separated : Separated Ψ' Ψ Eligibility.all := by
  intro i p a ha _ hΨ hΨ'
  obtain ⟨j, k, y, hy, hc⟩ := hΨ'
  rw [literal_Ψ' hy] at hc
  rcases Eligibility.first_literal ha with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact absurd hc.2.1 (fun h => nomatch h)
  · exact Eligibility.not_hasPartner_plusE hΨ
  · exact absurd hc.2.1 (fun h => nomatch h)

/-- **(L1) fails.** In the one class of `Ψ`, the unlinked `+e(X)` is complementary to `−e(b)`,
but the item at its place in the resolvent is `+e(a)`, complementary to no literal of `Ψ'`. -/
theorem not_keepsPartners :
    ¬ KeepsPartners Ψ' Ψ (Execution.rep Ψ Eligibility.all .maximal) Eligibility.all := by
  intro h
  have h0 : ((Execution.rep Ψ Eligibility.all .maximal Eligibility.κMax).resolvent Ψ)[0]? =
      some (.literal Eligibility.plusEa) := by
    rw [Eligibility.resolvent_rep Eligibility.first_maximal]
    rfl
  obtain ⟨u, hu, y, hy, hya⟩ := exists_unlinked_of_resolvent h0
  have hy' : y = Eligibility.plusE := by
    rcases Eligibility.literal_first hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact absurd (congrArg Literal.symbol hya) (fun h => nomatch h)
    · rfl
    · exact absurd (congrArg Literal.symbol hya) (fun h => nomatch h)
  subst hy'
  obtain ⟨j, k, z, hz, hc⟩ := h _ 0 u _ _ hu hy h0 trivial
    ⟨.eb, 0, Eligibility.minusEb, rfl, Eligibility.complementary_plusE_minusEb⟩
  rw [literal_Ψ' hz] at hc
  exact Eligibility.not_complementary_plusEa_minusEb hc

/-- **(L2) fails at `−e(b)`.** It has the complementary literal `+e(X)` in `Ψ`, none in `Ψ'`,
and none in the resolvent `[+e(a)]` of the class of `Ψ`. -/
theorem not_findsPartners :
    ¬ FindsPartners Ψ' Ψ (Execution.rep Ψ Eligibility.all .maximal) Eligibility.all := by
  intro h
  obtain ⟨κ, k, y, hy, hc⟩ := h .eb 0 Eligibility.minusEb rfl trivial not_hasPartner_Ψ'_minusEb
    ⟨.ce, 1, Eligibility.plusE, rfl, Eligibility.complementary_plusE_minusEb.symm⟩
  have hy' : ((Execution.rep Ψ Eligibility.all .maximal κ).resolvent Ψ)[k]? =
      some (.literal y) := hy
  rw [Eligibility.resolvent_rep Eligibility.first_maximal κ] at hy'
  rcases k with _ | k <;> simp at hy'
  subst hy'
  exact Eligibility.not_complementary_plusEa_minusEb hc.symm

/-- `Ψ` has finitely many classes: one (`Eligibility.first_maximal`). -/
theorem finiteClasses : Execution.FiniteClasses Ψ Eligibility.all .maximal :=
  ⟨[Eligibility.δ₁], fun δ hδ => Eligibility.first_maximal.complete δ hδ trivial⟩

/-- **(Rig) holds**: `Ψ` has finitely many classes. -/
theorem rigid :
    Rigid Ψ' Ψ (Execution.rep Ψ Eligibility.all .maximal) Eligibility.all .maximal :=
  Rigid.of_finiteClasses finiteClasses

/-- **`[+e(a)]` is the resolvent of a class of the staged execution**: the single instance of the
resolvent `[+e(a)]` of the class of `Ψ` (`Eligibility.staged_maximal`). -/
theorem staged_has :
    ∃ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ Eligibility.all .maximal))
        Eligibility.all .maximal,
      Clause.Variant (Execution.resolvent _ Eligibility.all .maximal κ)
        [.literal Eligibility.plusEa] := by
  have hacc := Eligibility.staged_maximal.accepted _ (List.mem_cons_self ..)
  refine ⟨Execution.mk _ _ _ _ hacc, ?_⟩
  have h := Execution.resolvent_mk_variant hacc
  rwa [Eligibility.resolvent_staged_piece] at h

/-- **`[+e(a)]` is the resolvent of no class of the direct execution**, whose one class has the
resolvent `[d]` (`Eligibility.direct_maximal`). -/
theorem direct_lacks (κ : Execution (direct Ψ' Ψ) Eligibility.all .maximal) :
    ¬ Clause.Variant (Execution.resolvent _ Eligibility.all .maximal κ)
      [.literal Eligibility.plusEa] := by
  intro hv
  obtain ⟨δ, hδ, ⟨e⟩⟩ := Eligibility.direct_maximal.complete _
    (Execution.rep_accepted _ _ _ κ) trivial
  rw [List.mem_singleton] at hδ
  subst hδ
  have hd := e.resolvent_variant (direct Ψ' Ψ)
  rw [Eligibility.resolvent_direct_d] at hd
  have h₁ := Clause.eq_of_variant_singleton
    (fun x hx _ => by rw [List.mem_singleton] at hx; subst hx; rfl) hv
  have h₂ := Clause.eq_of_variant_singleton
    (fun x hx _ => by rw [List.mem_singleton] at hx; subst hx; rfl) hd
  have h := h₂.symm.trans h₁
  simp at h

/-- The direct and the staged execution do not have the same resolvents. -/
theorem not_sameResolvents :
    ¬ Execution.SameResolvents (direct Ψ' Ψ) Eligibility.all .maximal
      (staged Ψ' Ψ (Execution.rep Ψ Eligibility.all .maximal)) Eligibility.all .maximal := by
  intro h
  obtain ⟨κ, hκ⟩ := staged_has
  obtain ⟨κ', hv⟩ := h.2 κ
  exact direct_lacks κ' (hv.symm.trans hκ)

/-- **Row 4 of Table `tab:irredundance`.** (Sep) and (Rig) hold, (L1) and (L2) fail, and
`[+e(a)]` is a resolvent of the staged execution and of no class of the direct execution. -/
theorem row :
    Separated Ψ' Ψ Eligibility.all ∧
      ¬ KeepsPartners Ψ' Ψ (Execution.rep Ψ Eligibility.all .maximal) Eligibility.all ∧
      ¬ FindsPartners Ψ' Ψ (Execution.rep Ψ Eligibility.all .maximal) Eligibility.all ∧
      Rigid Ψ' Ψ (Execution.rep Ψ Eligibility.all .maximal) Eligibility.all .maximal ∧
      (∃ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ Eligibility.all .maximal))
          Eligibility.all .maximal,
        Clause.Variant (Execution.resolvent _ Eligibility.all .maximal κ)
          [.literal Eligibility.plusEa]) ∧
      ∀ κ : Execution (direct Ψ' Ψ) Eligibility.all .maximal,
        ¬ Clause.Variant (Execution.resolvent _ Eligibility.all .maximal κ)
          [.literal Eligibility.plusEa] :=
  ⟨separated, not_keepsPartners, not_findsPartners, rigid, staged_has, direct_lacks⟩

end BothFailByInstantiation

/-! ## Row 5: only (L1) fails -/

namespace KeepsPartnersFails

/-- The clauses of `Ψ`. -/
inductive First where
  /-- `[−c(X), +e(X)]` -/
  | ce
  /-- `[+c(a)]` -/
  | ca
  /-- `[+e(b)]` -/
  | eb
  deriving DecidableEq, Repr

/-- The clauses of `Ψ'`. -/
inductive Rest where
  /-- `[−e(b)]` -/
  | eb
  /-- `[d]` -/
  | d
  deriving DecidableEq, Repr

/-- `Ψ = [−c(X), +e(X)] + [+c(a)] + [+e(b)]`. -/
def Ψ : First → Clause Sym
  | .ce => clauseCE
  | .ca => [.literal plusCA]
  | .eb => [.literal plusEB]

/-- `Ψ' = [−e(b)] + [d]`. -/
def Ψ' : Rest → Clause Sym
  | .eb => [.literal minusEB]
  | .d => [const .d]

/-- The literals of `Ψ`. -/
theorem literal_Ψ {i : First} {k : Nat} {y : Literal Sym} (h : (Ψ i)[k]? = some (.literal y)) :
    (i = .ce ∧ k = 0 ∧ y = minusCX) ∨ (i = .ce ∧ k = 1 ∧ y = plusEX) ∨
      (i = .ca ∧ k = 0 ∧ y = plusCA) ∨ (i = .eb ∧ k = 0 ∧ y = plusEB) := by
  cases i <;> rcases k with _ | _ | k <;> simp [Ψ, clauseCE] at h <;> subst h <;> simp

/-- The literals of `Ψ'`. -/
theorem literal_Ψ' {j : Rest} {k : Nat} {y : Literal Sym}
    (h : (Ψ' j)[k]? = some (.literal y)) : j = .eb ∧ k = 0 ∧ y = minusEB := by
  cases j <;> rcases k with _ | k <;> simp [Ψ', const] at h
  subst h
  exact ⟨rfl, rfl, rfl⟩

theorem hasPartner_minusCX : HasPartner Ψ minusCX := ⟨.ca, 0, plusCA, rfl, minusCX_plusCA⟩

/-- The literals of `Ψ` complementary to `−c(X)` have argument `a`. -/
theorem arg_of_complementary_minusCX {j : First} {k : Nat} {y : Literal Sym}
    (h : (Ψ j)[k]? = some (.literal y)) (hc : minusCX.Complementary y) : y.arg = .symbol .a := by
  rcases literal_Ψ h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact absurd rfl hc.1
  · exact absurd hc.2.1 (fun h => nomatch h)
  · rfl
  · exact absurd hc.2.1 (fun h => nomatch h)

/-- No literal of `Ψ` is complementary to a positive literal of `e`. -/
theorem not_hasPartner_Ψ_pos_e {t : Term Sym} : ¬ HasPartner Ψ ⟨.pos, .e, t⟩ := by
  rintro ⟨j, k, y, hy, hc⟩
  rcases literal_Ψ hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact absurd hc.2.1 (fun h => nomatch h)
  · exact absurd rfl hc.1
  · exact absurd rfl hc.1
  · exact absurd rfl hc.1

/-- **(Sep) holds.** -/
theorem separated : Separated Ψ' Ψ all := by
  intro i p a ha _ hΨ hΨ'
  obtain ⟨j, k, y, hy, hc⟩ := hΨ'
  obtain ⟨-, -, rfl⟩ := literal_Ψ' hy
  rcases literal_Ψ ha with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact absurd hc.2.1 (fun h => nomatch h)
  · exact not_hasPartner_Ψ_pos_e hΨ
  · exact absurd hc.2.1 (fun h => nomatch h)
  · exact not_hasPartner_Ψ_pos_e hΨ

/-- The interaction linking `−c(X)` in `[−c(X), +e(X)]` to `+c(a)`. -/
def linkCA : Interaction First :=
  pair .ce .ca 0 0

theorem linkCA_accepted : linkCA.Accepted Ψ all .maximal :=
  ⟨pair_admissible (a := minusCX) (b := plusCA) rfl rfl trivial minusCX_plusCA,
    pair_solvable (a := minusCX) (b := plusCA) rfl rfl (fun _ => .symbol .a) rfl,
    pair_complete
      (fun k₀ y hk hreq => by
        rcases literal_Ψ hk with ⟨-, rfl, -⟩ | ⟨-, -, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · rfl
        · exact absurd hreq.2 not_hasPartner_Ψ_pos_e
        · exact absurd h (fun h => nomatch h)
        · exact absurd h (fun h => nomatch h))
      (fun k₀ y hk _ => by
        rcases literal_Ψ hk with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, -⟩ | ⟨h, -⟩
        · exact absurd h (fun h => nomatch h)
        · exact absurd h (fun h => nomatch h)
        · rfl
        · exact absurd h (fun h => nomatch h))⟩

/-- The resolvent of `linkCA` is `[+e(a)]`. -/
theorem linkCA_resolvent : linkCA.resolvent Ψ = [.literal plusEA] := by
  have hX := unifier_slot_clauseCE linkCA_accepted (n := 0) (i := .ce) rfl rfl
    hasPartner_minusCX (fun _ _ _ => arg_of_complementary_minusCX)
  have h : ∀ μ : Nat → Term Sym,
      linkCA.resolventWith Ψ μ = [.literal (plusEX.subst fun y => μ (slot 0 y))] := fun _ => rfl
  rw [resolvent, h, plusEX_subst hX]

/-- The class of `linkCA`. -/
noncomputable def linkClass : Execution Ψ all .maximal :=
  Execution.mk Ψ all .maximal linkCA linkCA_accepted

theorem resolvent_rep_linkClass :
    (Execution.rep Ψ all .maximal linkClass).resolvent Ψ = [.literal plusEA] :=
  resolvent_rep_of linkCA_accepted (fun _ => rfl) linkCA_resolvent

/-- **(L1) fails.** In the class of `linkCA`, the unlinked `+e(X)` is complementary to `−e(b)`,
while the item at its place in the resolvent is `+e(a)`, complementary to no literal of `Ψ'`. -/
theorem not_keepsPartners : ¬ KeepsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all := by
  intro h
  have hacc := Execution.rep_accepted Ψ all .maximal linkClass
  obtain ⟨e⟩ := Execution.isomorphic_rep Ψ all .maximal linkCA linkCA_accepted
  have hn : (Execution.rep Ψ all .maximal linkClass).instances[e.toFun 0]? = some .ce :=
    (e.label 0 (by decide)).trans rfl
  have hlit : (Execution.rep Ψ all .maximal linkClass).literal Ψ ⟨e.toFun 0, 1⟩ = some plusEX :=
    literal_eq_some.2 (item_eq_some.2 ⟨.ce, hn, rfl⟩)
  have hun :
      (⟨e.toFun 0, 1⟩ : Occurrence) ∈ (Execution.rep Ψ all .maximal linkClass).unlinked Ψ := by
    refine mem_unlinked.2 ⟨mem_occurrences_of_item_eq_some (literal_eq_some.1 hlit), fun he => ?_⟩
    obtain ⟨a, ha, -, ha'⟩ := hacc.admissible.hasPartner_of_mem_endpoints he
    rw [hlit] at ha
    cases ha
    exact not_hasPartner_Ψ_pos_e ha'
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hun
  have hres := getElem?_resolventWith_literal
    (μ := ((Execution.rep Ψ all .maximal linkClass).unifier Ψ).getD Term.var) hp hlit
  have hX := unifier_slot_clauseCE hacc hn rfl hasPartner_minusCX
    (fun _ _ _ => arg_of_complementary_minusCX)
  rw [plusEX_subst hX] at hres
  obtain ⟨j, k, y, hy, hc⟩ := h linkClass p _ plusEX plusEA hp hlit hres trivial
    ⟨.eb, 0, minusEB, rfl, plusEX_minusEB⟩
  obtain ⟨-, -, rfl⟩ := literal_Ψ' hy
  exact not_plusEA_minusEB hc

/-- **(L2) holds.** The only literal of `Ψ'` is `−e(b)`, and the class of `[+e(b)]` alone has
resolvent `[+e(b)]`. -/
theorem findsPartners : FindsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all := by
  intro j p s hs _ _ _
  obtain ⟨-, -, rfl⟩ := literal_Ψ' hs
  have hacc : (single First.eb).Accepted Ψ all .maximal :=
    single_accepted_of rfl not_hasPartner_Ψ_pos_e
  have hR := resolvent_rep_of hacc (fun _ => rfl) (resolvent_single rfl fun _ => rfl)
  exact ⟨Execution.mk Ψ all .maximal (single First.eb) hacc, 0, plusEB, by simp [hR],
    plusEB_minusEB.symm⟩

/-- Every literal of `Ψ` with a complementary literal in `Ψ` is the first item of its clause. -/
theorem linkableAt (δ : Interaction First) : LinkableAt (fun _ => 0) Ψ all δ := by
  intro i _ k a hk _ hpart
  rcases literal_Ψ hk with ⟨-, rfl, -⟩ | ⟨-, -, rfl⟩ | ⟨-, rfl, -⟩ | ⟨-, -, rfl⟩
  · rfl
  · exact absurd hpart not_hasPartner_Ψ_pos_e
  · rfl
  · exact absurd hpart not_hasPartner_Ψ_pos_e

/-- **`Ψ` has two classes**: every accepted interaction over `Ψ` is isomorphic to `linkCA` or to
`[+e(b)]` alone. -/
theorem finiteClasses : Execution.FiniteClasses Ψ all .maximal := by
  refine ⟨[linkCA, single .eb], fun δ h => ?_⟩
  rcases h.admissible.single_or_pair _ (linkableAt δ) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · cases i
    · exact absurd h (single_not_accepted (k := 0) rfl ⟨trivial, hasPartner_minusCX⟩)
    · exact absurd h (single_not_accepted (k := 0) rfl
        ⟨trivial, .ce, 0, minusCX, rfl, minusCX_plusCA.symm⟩)
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ⟨Iso.refl _⟩⟩
  · cases i <;> cases j <;> simp [Ψ, clauseCE] at ha hb <;> subst ha hb <;>
      first
      | exact ⟨_, List.mem_cons_self, hiso⟩
      | exact ⟨_, List.mem_cons_self, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩
      | exact absurd rfl hab.1
      | exact absurd hab.2.1 (by decide)

/-- **(Rig) holds**: `Ψ` has finitely many classes. -/
theorem rigid : Rigid Ψ' Ψ (Execution.rep Ψ all .maximal) all .maximal :=
  Rigid.of_finiteClasses finiteClasses

/-- **`[+e(a)]` is a resolvent of the staged execution**: the resolvent of the class of `linkCA`,
alone, is complementary to no literal of the staged programme. -/
theorem staged_has :
    ∃ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal,
      Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal plusEA] := by
  refine exists_class_single (P := staged Ψ' Ψ (Execution.rep Ψ all .maximal))
    (i := Sum.inr linkClass) resolvent_rep_linkClass (fun _ => rfl) ?_
  intro hp
  rcases hasPartner_sumElim.1 hp with ⟨j, k, y, hy, hc⟩ | hp
  · obtain ⟨-, -, rfl⟩ := literal_Ψ' hy
    exact not_plusEA_minusEB hc
  · exact not_hasPartner_Ψ_pos_e (hasPartner_of_resolvents hp)

/-- **`[+e(a)]` is the resolvent of no class of the direct execution.** Its only possible
sources are `+e(X)`, complementary to `−e(b)` and so linked in every class, and `+e(b)`, which
has no instance `+e(a)`. -/
theorem direct_lacks (κ : Execution (direct Ψ' Ψ) all .maximal) :
    ¬ Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal plusEA] := by
  refine not_variant_of_required (fun _ => rfl) ?_ κ
  intro i k y σ hy hb
  cases i with
  | inl j =>
      obtain ⟨-, -, rfl⟩ := literal_Ψ' hy
      exact absurd (congrArg Literal.sign hb) (fun h => nomatch h)
  | inr i =>
      rcases literal_Ψ hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      · exact absurd (congrArg Literal.sign hb) (fun h => nomatch h)
      · exact hasPartner_sumElim.2 (Or.inl ⟨.eb, 0, minusEB, rfl, plusEX_minusEB⟩)
      · exact absurd (congrArg Literal.symbol hb) (fun h => nomatch h)
      · exact absurd (congrArg Literal.arg hb) (fun h => nomatch h)

/-- The direct and the staged execution do not have the same resolvents. -/
theorem not_sameResolvents :
    ¬ Execution.SameResolvents (direct Ψ' Ψ) all .maximal
      (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal := by
  intro h
  obtain ⟨κ, hκ⟩ := staged_has
  obtain ⟨κ', hv⟩ := h.2 κ
  exact direct_lacks κ' (hv.symm.trans hκ)

/-- **Row 5 of Table `tab:irredundance`.** (Sep), (L2) and (Rig) hold, (L1) fails, and `[+e(a)]`
is a resolvent of the staged execution and of no class of the direct execution. -/
theorem row :
    Separated Ψ' Ψ all ∧ ¬ KeepsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all ∧
      FindsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all ∧
      Rigid Ψ' Ψ (Execution.rep Ψ all .maximal) all .maximal ∧
      (∃ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal,
        Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal plusEA]) ∧
      ∀ κ : Execution (direct Ψ' Ψ) all .maximal,
        ¬ Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal plusEA] :=
  ⟨separated, not_keepsPartners, findsPartners, rigid, staged_has, direct_lacks⟩

end KeepsPartnersFails

/-! ## Row 6: only (L2) fails -/

namespace FindsPartnersFails

/-- The clauses of `Ψ`. -/
inductive First where
  /-- `[−c(X), +e(X)]` -/
  | ce
  /-- `[+c(a)]` -/
  | ca
  deriving DecidableEq, Repr

/-- The clauses of `Ψ'`. -/
inductive Rest where
  /-- `[−e(b)]` -/
  | eb
  /-- `[−e(a)]` -/
  | ea
  /-- `[d]` -/
  | d
  deriving DecidableEq, Repr

/-- `Ψ = [−c(X), +e(X)] + [+c(a)]`. -/
def Ψ : First → Clause Sym
  | .ce => clauseCE
  | .ca => [.literal plusCA]

/-- `Ψ' = [−e(b)] + [−e(a)] + [d]`. -/
def Ψ' : Rest → Clause Sym
  | .eb => [.literal minusEB]
  | .ea => [.literal minusEA]
  | .d => [const .d]

/-- The literals of `Ψ`. -/
theorem literal_Ψ {i : First} {k : Nat} {y : Literal Sym} (h : (Ψ i)[k]? = some (.literal y)) :
    (i = .ce ∧ k = 0 ∧ y = minusCX) ∨ (i = .ce ∧ k = 1 ∧ y = plusEX) ∨
      (i = .ca ∧ k = 0 ∧ y = plusCA) := by
  cases i <;> rcases k with _ | _ | k <;> simp [Ψ, clauseCE] at h <;> subst h <;> simp

/-- The literals of `Ψ'`. -/
theorem literal_Ψ' {j : Rest} {k : Nat} {y : Literal Sym}
    (h : (Ψ' j)[k]? = some (.literal y)) :
    (j = .eb ∧ k = 0 ∧ y = minusEB) ∨ (j = .ea ∧ k = 0 ∧ y = minusEA) := by
  cases j <;> rcases k with _ | k <;> simp [Ψ', const] at h <;> subst h <;> simp

theorem hasPartner_minusCX : HasPartner Ψ minusCX := ⟨.ca, 0, plusCA, rfl, minusCX_plusCA⟩

/-- The literals of `Ψ` complementary to `−c(X)` have argument `a`. -/
theorem arg_of_complementary_minusCX {j : First} {k : Nat} {y : Literal Sym}
    (h : (Ψ j)[k]? = some (.literal y)) (hc : minusCX.Complementary y) : y.arg = .symbol .a := by
  rcases literal_Ψ h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact absurd rfl hc.1
  · exact absurd hc.2.1 (fun h => nomatch h)
  · rfl

/-- No literal of `Ψ` is complementary to a positive literal of `e`. -/
theorem not_hasPartner_Ψ_pos_e {t : Term Sym} : ¬ HasPartner Ψ ⟨.pos, .e, t⟩ := by
  rintro ⟨j, k, y, hy, hc⟩
  rcases literal_Ψ hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact absurd hc.2.1 (fun h => nomatch h)
  · exact absurd rfl hc.1
  · exact absurd rfl hc.1

/-- **Every literal of the resolvent of an accepted interaction over `Ψ` is `+e(a)`.** The
literals `−c(X)` and `+c(a)` are complementary to each other, so they are linked; the unlinked
`+e(X)` shows `+e(a)`. -/
theorem resolvent_literal {δ : Interaction First} (hδ : δ.Accepted Ψ all .maximal) {p : Nat}
    {b : Literal Sym} (h : (δ.resolvent Ψ)[p]? = some (.literal b)) : b = plusEA := by
  obtain ⟨u, hu, y, hy, rfl⟩ := exists_unlinked_of_resolvent h
  have hnp := not_hasPartner_of_unlinked hδ (List.mem_of_getElem? hu) hy
  obtain ⟨i, hi, hk⟩ := item_eq_some.1 (literal_eq_some.1 hy)
  rcases literal_Ψ hk with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
  · exact absurd hasPartner_minusCX hnp
  · exact plusEX_subst (unifier_slot_clauseCE hδ hi rfl hasPartner_minusCX
      (fun _ _ _ => arg_of_complementary_minusCX))
  · exact absurd ⟨.ce, 0, minusCX, rfl, minusCX_plusCA.symm⟩ hnp

/-- **(Sep) holds.** -/
theorem separated : Separated Ψ' Ψ all := by
  intro i p a ha _ hΨ hΨ'
  obtain ⟨j, k, y, hy, hc⟩ := hΨ'
  rcases literal_Ψ ha with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · rcases literal_Ψ' hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      exact absurd hc.2.1 (fun h => nomatch h)
  · exact not_hasPartner_Ψ_pos_e hΨ
  · rcases literal_Ψ' hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      exact absurd hc.2.1 (fun h => nomatch h)

/-- **(L1) holds.** Every literal of a resolvent is `+e(a)`, complementary to `−e(a)`. -/
theorem keepsPartners : KeepsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all := by
  intro κ p u r a _ _ ha _ _
  rw [resolvent_literal (Execution.rep_accepted Ψ all .maximal κ) ha]
  exact ⟨.ea, 0, minusEA, rfl, plusEA_minusEA⟩

/-- No literal of the resolvent of a class of `Ψ` is complementary to `−e(b)`. -/
theorem not_hasPartner_resolvents_minusEB :
    ¬ HasPartner (fun κ => (Execution.rep Ψ all .maximal κ).resolvent Ψ) minusEB := by
  rintro ⟨κ, k, y, hy, hc⟩
  rw [resolvent_literal (Execution.rep_accepted Ψ all .maximal κ) hy] at hc
  exact not_plusEA_minusEB hc.symm

/-- **(L2) fails at `−e(b)`.** It has the complementary literal `+e(X)` in `Ψ`, none in `Ψ'`,
and none in the resolvents of the classes of `Ψ`. -/
theorem not_findsPartners : ¬ FindsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all := by
  intro h
  refine not_hasPartner_resolvents_minusEB (h .eb 0 minusEB rfl trivial ?_
    ⟨.ce, 1, plusEX, rfl, plusEX_minusEB.symm⟩)
  rintro ⟨j, k, y, hy, hc⟩
  rcases literal_Ψ' hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact absurd rfl hc.1

/-- Every literal of `Ψ` with a complementary literal in `Ψ` is the first item of its clause. -/
theorem linkableAt (δ : Interaction First) : LinkableAt (fun _ => 0) Ψ all δ := by
  intro i _ k a hk _ hpart
  rcases literal_Ψ hk with ⟨-, rfl, -⟩ | ⟨-, -, rfl⟩ | ⟨-, rfl, -⟩
  · rfl
  · exact absurd hpart not_hasPartner_Ψ_pos_e
  · rfl

/-- **`Ψ` has one class**: every accepted interaction over `Ψ` is isomorphic to the one linking
`−c(X)` to `+c(a)`. -/
theorem finiteClasses : Execution.FiniteClasses Ψ all .maximal := by
  refine ⟨[pair .ce .ca 0 0], fun δ h => ?_⟩
  rcases h.admissible.single_or_pair _ (linkableAt δ) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · cases i
    · exact absurd h (single_not_accepted (k := 0) rfl ⟨trivial, hasPartner_minusCX⟩)
    · exact absurd h (single_not_accepted (k := 0) rfl
        ⟨trivial, .ce, 0, minusCX, rfl, minusCX_plusCA.symm⟩)
  · cases i <;> cases j <;> simp [Ψ, clauseCE] at ha hb <;> subst ha hb <;>
      first
      | exact absurd rfl hab.1
      | exact ⟨_, List.mem_singleton_self _, hiso⟩
      | exact ⟨_, List.mem_singleton_self _, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩

/-- **(Rig) holds**: `Ψ` has finitely many classes. -/
theorem rigid : Rigid Ψ' Ψ (Execution.rep Ψ all .maximal) all .maximal :=
  Rigid.of_finiteClasses finiteClasses

/-- **`[−e(b)]` is a resolvent of the staged execution**: the clause `[−e(b)]` of `Ψ'`, alone,
is complementary to no literal of the staged programme. -/
theorem staged_has :
    ∃ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal,
      Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal minusEB] := by
  refine exists_class_single (P := staged Ψ' Ψ (Execution.rep Ψ all .maximal))
    (i := Sum.inl Rest.eb) rfl (fun _ => rfl) ?_
  intro hp
  rcases hasPartner_sumElim.1 hp with ⟨j, k, y, hy, hc⟩ | hp
  · rcases literal_Ψ' hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact absurd rfl hc.1
  · exact not_hasPartner_resolvents_minusEB hp

/-- **`[−e(b)]` is the resolvent of no class of the direct execution.** Its only possible
source is the literal `−e(b)` itself, complementary to `+e(X)` and so linked in every class. -/
theorem direct_lacks (κ : Execution (direct Ψ' Ψ) all .maximal) :
    ¬ Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal minusEB] := by
  refine not_variant_of_required (fun _ => rfl) ?_ κ
  intro i k y σ hy hb
  cases i with
  | inl j =>
      rcases literal_Ψ' hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      · exact hasPartner_sumElim.2 (Or.inr ⟨.ce, 1, plusEX, rfl, plusEX_minusEB.symm⟩)
      · exact absurd (congrArg Literal.arg hb) (fun h => nomatch h)
  | inr i =>
      rcases literal_Ψ hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      · exact absurd (congrArg Literal.symbol hb) (fun h => nomatch h)
      · exact absurd (congrArg Literal.sign hb) (fun h => nomatch h)
      · exact absurd (congrArg Literal.symbol hb) (fun h => nomatch h)

/-- The direct and the staged execution do not have the same resolvents. -/
theorem not_sameResolvents :
    ¬ Execution.SameResolvents (direct Ψ' Ψ) all .maximal
      (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal := by
  intro h
  obtain ⟨κ, hκ⟩ := staged_has
  obtain ⟨κ', hv⟩ := h.2 κ
  exact direct_lacks κ' (hv.symm.trans hκ)

/-- **Row 6 of Table `tab:irredundance`.** (Sep), (L1) and (Rig) hold, (L2) fails, and `[−e(b)]`
is a resolvent of the staged execution and of no class of the direct execution. -/
theorem row :
    Separated Ψ' Ψ all ∧ KeepsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all ∧
      ¬ FindsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all ∧
      Rigid Ψ' Ψ (Execution.rep Ψ all .maximal) all .maximal ∧
      (∃ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal,
        Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal minusEB]) ∧
      ∀ κ : Execution (direct Ψ' Ψ) all .maximal,
        ¬ Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal minusEB] :=
  ⟨separated, keepsPartners, not_findsPartners, rigid, staged_has, direct_lacks⟩

end FindsPartnersFails

/-! ## Row 7: (Rig) fails, on counts -/

namespace RigidFails

/-- `Ψ = [+b, −b, +e]`, the first part of `Examples/Staging/WitnessSymmetry.lean`. -/
abbrev Ψ := WitnessSymmetry.Ψ

/-- `Ψ' = [−e, a] + [−e, d]`, the rest of `Examples/Staging/WitnessSymmetry.lean`. -/
abbrev Ψ' := WitnessSymmetry.Ψ'

/-- `Ψ` has no variables. -/
theorem ground : Ground Ψ := by
  intro i p x hx ρ
  rcases p with _ | _ | _ | p <;> simp [Ψ, WitnessSymmetry.Ψ] at hx <;> subst hx <;> rfl

/-- The only literal of `Ψ'` is `−e`. -/
theorem literal_Ψ' {j : WitnessSymmetry.Cap} {k : Nat} {y : Literal WitnessSymmetry.Sym}
    (h : (Ψ' j)[k]? = some (.literal y)) : y = WitnessSymmetry.minusE := by
  rcases k with _ | _ | k <;> simp [Ψ', WitnessSymmetry.Ψ'] at h
  exact h.symm

/-- **(Sep) holds.** The literals of `Ψ` with a complementary literal in `Ψ` are `+b` and `−b`,
and `−e`, the only literal of `Ψ'`, is complementary to neither. -/
theorem separated : Separated Ψ' Ψ WitnessSymmetry.all := by
  intro i p a ha _ hΨ hΨ'
  obtain ⟨j, k, y, hy, hc⟩ := hΨ'
  rw [literal_Ψ' hy] at hc
  rcases WitnessSymmetry.first_literal ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact absurd hc.2.1 (fun h => nomatch h)
  · exact absurd hc.2.1 (fun h => nomatch h)
  · exact WitnessSymmetry.not_hasPartner_plusE hΨ

/-- **(H2) holds**: the one clause of `Ψ` is the clause of the instance of the loop `C₁`, an
accepted interaction over `Ψ`. -/
theorem inPieces :
    InPieces Ψ' Ψ (Execution.rep Ψ WitnessSymmetry.all .maximal) WitnessSymmetry.all := by
  intro i _ _ _ _ _
  obtain ⟨e⟩ := Execution.isomorphic_rep Ψ WitnessSymmetry.all .maximal (Cycles.loopAt ())
    (WitnessSymmetry.loop_accepted WitnessSymmetry.firstOK_maximal)
  exact ⟨_, List.mem_iff_getElem?.2 ⟨_, (e.label 0 (by decide)).trans rfl⟩⟩

/-- **(L1) and (L2) hold**: `Ψ` has no variables, and (Sep) and (H2) hold (Propositions 4.15
and 4.16, `Ground.keepsPartners_findsPartners`). -/
theorem keepsPartners_findsPartners :
    KeepsPartners Ψ' Ψ (Execution.rep Ψ WitnessSymmetry.all .maximal) WitnessSymmetry.all ∧
      FindsPartners Ψ' Ψ (Execution.rep Ψ WitnessSymmetry.all .maximal) WitnessSymmetry.all :=
  ground.keepsPartners_findsPartners
    (fun κ => (Execution.rep_accepted Ψ WitnessSymmetry.all .maximal κ).admissible)
    separated inPieces

/-- **`[a, d]` is the resolvent of exactly one class of the direct execution**
(`WitnessSymmetry.direct_maximal`). -/
theorem exactlyWith_direct :
    Execution.ExactlyWith (direct Ψ' Ψ) WitnessSymmetry.all .maximal WitnessSymmetry.ad 1 :=
  WitnessSymmetry.direct_maximal.exactlyWith

/-- **`[a, d]` is the resolvent of exactly two classes of the staged execution**
(`WitnessSymmetry.staged_maximal`). -/
theorem exactlyWith_staged :
    Execution.ExactlyWith (staged Ψ' Ψ (Execution.rep Ψ WitnessSymmetry.all .maximal))
      WitnessSymmetry.all .maximal WitnessSymmetry.ad 2 :=
  WitnessSymmetry.staged_maximal.exactlyWith

/-- The direct and the staged execution do not have the same counts. -/
theorem not_sameCounts :
    ¬ Execution.SameCounts (direct Ψ' Ψ) WitnessSymmetry.all .maximal
      (staged Ψ' Ψ (Execution.rep Ψ WitnessSymmetry.all .maximal)) WitnessSymmetry.all
      .maximal :=
  Execution.not_sameCounts_of_exactlyWith exactlyWith_direct exactlyWith_staged (by decide)

/-- **(Rig) fails**: with (Sep), (L1) and (L2) it would give the same counts (Corollary 4.8,
item 3, `sameCounts_maximal`). -/
theorem not_rigid :
    ¬ Rigid Ψ' Ψ (Execution.rep Ψ WitnessSymmetry.all .maximal) WitnessSymmetry.all .maximal :=
  fun hrig => not_sameCounts (sameCounts_maximal separated keepsPartners_findsPartners.1
    keepsPartners_findsPartners.2 hrig).symm

/-- **The witness symmetry of this row**, by Proposition 4.21 on counts
(`exists_symmetry_of_not_sameCounts`): some class of `Ψ` that occurs in a staged class has a
self-isomorphism that moves the instance of an unlinked occurrence, its representative is not a
tree, and `Ψ` and the direct programme have infinitely many classes. -/
theorem symmetry :
    (∃ κ : Execution Ψ WitnessSymmetry.all .maximal,
      (∃ ε : Interaction (WitnessSymmetry.Cap ⊕ Execution Ψ WitnessSymmetry.all .maximal),
        ε.Accepted (staged Ψ' Ψ (Execution.rep Ψ WitnessSymmetry.all .maximal))
          WitnessSymmetry.all .maximal ∧ Sum.inr κ ∈ ε.instances) ∧
      (∃ (e : Iso (Execution.rep Ψ WitnessSymmetry.all .maximal κ)
          (Execution.rep Ψ WitnessSymmetry.all .maximal κ)) (u : Occurrence),
        u ∈ (Execution.rep Ψ WitnessSymmetry.all .maximal κ).unlinked Ψ ∧
          e.toFun u.inst ≠ u.inst) ∧
      ¬ (Execution.rep Ψ WitnessSymmetry.all .maximal κ).IsTree) ∧
    ¬ Execution.FiniteClasses Ψ WitnessSymmetry.all .maximal ∧
      ¬ Execution.FiniteClasses (direct Ψ' Ψ) WitnessSymmetry.all .maximal :=
  exists_symmetry_of_not_sameCounts separated keepsPartners_findsPartners.1
    keepsPartners_findsPartners.2 not_sameCounts

/-- **Row 7 of Table `tab:irredundance`.** (Sep), (L1) and (L2) hold, (Rig) fails, and `[a, d]` is
the resolvent of one class of the direct execution and of two classes of the staged execution. -/
theorem row :
    Separated Ψ' Ψ WitnessSymmetry.all ∧
      KeepsPartners Ψ' Ψ (Execution.rep Ψ WitnessSymmetry.all .maximal) WitnessSymmetry.all ∧
      FindsPartners Ψ' Ψ (Execution.rep Ψ WitnessSymmetry.all .maximal) WitnessSymmetry.all ∧
      ¬ Rigid Ψ' Ψ (Execution.rep Ψ WitnessSymmetry.all .maximal) WitnessSymmetry.all .maximal ∧
      Execution.ExactlyWith (direct Ψ' Ψ) WitnessSymmetry.all .maximal WitnessSymmetry.ad 1 ∧
      Execution.ExactlyWith (staged Ψ' Ψ (Execution.rep Ψ WitnessSymmetry.all .maximal))
        WitnessSymmetry.all .maximal WitnessSymmetry.ad 2 :=
  ⟨separated, keepsPartners_findsPartners.1, keepsPartners_findsPartners.2, not_rigid,
    exactlyWith_direct, exactlyWith_staged⟩

end RigidFails

end Irredundance

end Examples

end TranscendentalSyntax
