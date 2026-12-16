import TranscendentalSyntax.Staging.Associativity
import TranscendentalSyntax.Staging.Blocks
import TranscendentalSyntax.Staging.Completeness
import TranscendentalSyntax.Staging.Contraction
import TranscendentalSyntax.Staging.Counting
import TranscendentalSyntax.Staging.FiniteCase
import TranscendentalSyntax.Staging.Instantiation
import TranscendentalSyntax.Staging.Rigidity
import TranscendentalSyntax.Staging.Surjection
import TranscendentalSyntax.Execution.Degree
import TranscendentalSyntax.Execution.Invariance
import TranscendentalSyntax.Execution.Readings
import TranscendentalSyntax.Execution.Rigidity
import TranscendentalSyntax.Execution.Trees

/-!
# Inclusions of resolvents, the ground case and the classification of failures

The direct programme `direct Ψ' Ψ` and the staged programme `staged Ψ' Ψ (Execution.rep Ψ A
.maximal)` of `Staging/Staging.lean` are executed on the same symbols `A`, under structural
maximality, the paper's saturation. Their executions are the paper's union classes `U` and staged
classes `S` (Section 4). This module compares their resolvents, the paper's entries, as sets (the
reading `Execution.SameResolvents` of `Execution/Readings.lean`, the paper's `≃_E`) and with their
counts (`Execution.SameCounts`, the paper's `≃_#`).

* **The two inclusions** (Corollary 4.9, `cor:inclusions`). Under (Sep), the resolvent of each
  class of `U` is a variant of the resolvent of a class of `S` (`exists_staged_of_separated`, by
  contraction); under (L1) and (L2), the resolvent of each class of `S` is a variant of the
  resolvent of a class of `U` (`exists_direct_of_keepsPartners`, by expansion). Contrapositively,
  a resolvent of `U` that is not one of `S` makes (Sep) fail (`not_separated_of_direct_only`), and
  a resolvent of `S` that is not one of `U` makes (L1) or (L2) fail
  (`not_keepsPartners_or_not_findsPartners_of_staged_only`).
* **(H2) on accepted interactions** (`inPieces_rep_iff`). For the classes of an execution, the
  condition (H2) of Definition 4.14 (`InPieces`, `Staging/Instantiation.lean`) says that each
  clause it concerns is the clause of an instance of some accepted interaction, whatever the
  representatives.
* **The ground case** (Corollary 4.17, `cor:ground`). When `Ψ` has no variables, (Sep) and (H2)
  give `U ≃_E S` (`Ground.sameResolvents`). More generally (Sep), (H2) and (Hbr) do
  (`VariablesSeparated.sameResolvents`), by Propositions 4.15 and 4.16 and Corollary 4.8, item 1
  (`sameResolvents_maximal`, `Staging/Counting.lean`). If moreover the first stage or the
  direct execution has finitely many classes, `U ≃_# S` (`Ground.sameCounts`), by Corollary 4.13
  (`Staging/FiniteCase.lean`). So for three programmes without variables whose
  two bracketings satisfy (Sep) and (H2), and whose union has finitely many classes, the staged
  executions of the two bracketings have the same counts (`Ground.sameCounts_bracketings`): the
  union is presented in the order of each bracketing, and the two presentations have the same
  counts (`sameCounts_unions`, `Staging/Associativity.lean`).
* **The classification of failures** (Proposition 4.21, `prop:classification`, its claims on
  sets). If `U ≄_E S`, then (Sep), (L1) or (L2) fails (`not_conditions_of_not_sameResolvents`), and:
  1. a failure of (Sep) is a literal of `Ψ` with complementary literals both in `Ψ` and in `Ψ'`
     (`exists_competition_of_not_separated`): competition;
  2. a failure of (L2) at a literal `s` of `Ψ'`, with a complementary literal `r` of `Ψ` at
     position `q` of the clause `Ψ i`, falls under the first of three cases that applies
     (`findsPartners_failure_cases`): (a) `r` is complementary to a literal of `Ψ`, so it is linked
     at every instance of `Ψ i` in every accepted interaction over `Ψ`, and (Sep) fails
     (consumption); (b) no accepted interaction over `Ψ` has an instance of `Ψ i` (drop-out);
     (c) some class of `Ψ` has one, and at each such instance `r` is unlinked and the item at its
     place in the resolvent, an instance of `r`, is not complementary to `s` (instantiation);
  3. a failure of (L1) is an unlinked literal of a piece complementary to a literal of `Ψ'` whose
     instance in the resolvent is complementary to none
     (`exists_instantiation_of_not_keepsPartners`): instantiation.

  On counts (`exists_symmetry_of_not_sameCounts`): if (Sep), (L1) and (L2) hold and `U ≄_# S`,
  then (Rig) fails. Some class of `Ψ` with an instance in an accepted staged interaction has a
  representative with a self-isomorphism that moves the instance of an unlinked occurrence
  (witness symmetry). That representative is not a tree, and neither `Ψ` nor the union has
  finitely many classes. The proof is the paper's: Corollary 4.8, item 3
  (`sameCounts_maximal`), Lemma 4.11 (`Interaction.Iso.toFun_eq_self_of_isTree`) and
  Proposition 4.12 (`Rigid.of_finiteClasses`, `Rigid.of_finiteClasses_direct_maximal`).

Sources. The paper's Corollary 4.9 (`cor:inclusions`): "(1) If `E_U ∖ E_S ≠ ∅`, then (Sep)
fails. (2) If `E_S ∖ E_U ≠ ∅`, then (L1) or (L2) fails", proved there from Lemmas 4.5 and 4.6;
the appendix on Lean declarations files it under item F36. Corollary 4.17 (`cor:ground`, item
F44): "Let `Ψ` have no variables, and assume (Sep) and (H2′). Then `U ≃_E S`, and `U ≃_# S` if
moreover `Ex(Ψ)` or `Ex(Ψ' ⊎ Ψ)` is finite. In particular, a ground triple whose two bracketings
both satisfy (Sep) and (H2′), and whose union `Ex(Φ₁ ⊎ Φ₂ ⊎ Φ₃)` is finite, satisfies
associativity up to presentation." Associativity is ES2022's Theorem 5.20,
`Ex(Φ₁ ⊎ Ex(Φ₂ ⊎ Φ₃)) = Ex(Ex(Φ₁ ⊎ Φ₂) ⊎ Φ₃)`; "up to presentation" is read as `≃_#`, and
`Ex(Φ₁ ⊎ Φ₂) ⊎ Φ₃` is presented as `Φ₃` next to `Ex(Φ₁ ⊎ Φ₂)`. Finiteness is finitely many
classes. The remark after the corollary ("Replacing its `+e(X)` by `+e(Y)` restores (Hbr), hence
(Inst), and the two sides agree") is the case of `VariablesSeparated.sameResolvents`.
Proposition 4.21 (`prop:classification`, no item of the appendix): "Suppose that `U ≄_E S`. Then
(Sep), (L1) or (L2) fails, and every such failure exhibits one of the mechanisms of Section 3.2",
with cases 1 to 3 as above, and "Suppose instead that (Sep), (L1) and (L2) hold and `U ≄_# S`.
Then (Rig) fails: some class of `Ψ` that occurs in a staged class has an automorphism that moves a
free port (witness symmetry). That class is not a tree, and `Ex(Ψ)` and `Ex(Ψ' ⊎ Ψ)` both have
infinitely many classes."

In the paper's star bracketing every symbol is in `A`, the pieces are the representatives of the
classes of `Ψ`, and the second stage is executed on the same symbols as the first: here both
stages use `A`, as Theorem 4.7 does under structural maximality (`Staging/Surjection.lean`).
The paper's "ray" is a literal, "dual" is complementary, "star" is a clause, "free port" an
unlinked occurrence, and "`u_κ(r)`" the item at the place of `r` in the resolvent of `rep κ`.
-/

namespace TranscendentalSyntax

universe u u' w v

namespace Staging

open Interaction

variable {ι : Type u} {ι' : Type u'} {Symbol : Type v}

/-! ### Clauses of instances along isomorphisms -/

/-- An isomorphism keeps the clauses of the instances. -/
private theorem mem_instances_of_iso {δ δ' : Interaction ι} (e : Iso δ δ') {i : ι}
    (hi : i ∈ δ.instances) : i ∈ δ'.instances := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hi
  exact List.mem_iff_getElem?.2 ⟨_, (e.label n (List.getElem?_eq_some_iff.1 hn).1).trans hn⟩

/-- An accepted interaction with an instance of a clause makes the representative of its class
have one. -/
private theorem exists_rep_of_mem_instances {P : ι → Clause Symbol} {A : Symbol → Prop}
    {c : Completion} {δ : Interaction ι} (hδ : δ.Accepted P A c) {i : ι}
    (hi : i ∈ δ.instances) : ∃ κ, i ∈ (Execution.rep P A c κ).instances := by
  obtain ⟨e⟩ := Execution.isomorphic_rep P A c δ hδ
  exact ⟨_, mem_instances_of_iso e hi⟩

/-- **(H2) for the classes of an execution**, read on accepted interactions: each clause of `Ψ`
with a literal of a symbol of `C` that is complementary to a literal of `Ψ'` is the clause of an
instance of some accepted interaction over `Ψ`. -/
theorem inPieces_rep_iff {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol} {A C : Symbol → Prop}
    {c : Completion} :
    InPieces Ψ' Ψ (Execution.rep Ψ A c) C ↔
      ∀ i (p : Nat) r, (Ψ i)[p]? = some (.literal r) → C r.symbol → HasPartner Ψ' r →
        ∃ δ : Interaction ι, δ.Accepted Ψ A c ∧ i ∈ δ.instances := by
  constructor
  · intro h i p r hr hC hr'
    obtain ⟨κ, hκ⟩ := h i p r hr hC hr'
    exact ⟨_, Execution.rep_accepted Ψ A c κ, hκ⟩
  · intro h i p r hr hC hr'
    obtain ⟨δ, hδ, hi⟩ := h i p r hr hC hr'
    exact exists_rep_of_mem_instances hδ hi

section Readings

variable [DecidableEq Symbol] {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
  {A : Symbol → Prop}

/-! ### Corollary 4.9: the two inclusions -/

/-- **Corollary 4.9, by contraction.** Under (Sep), the resolvent of each class of the direct
execution is a variant of the resolvent of some class of the staged execution: the contraction of
its representative (Lemma 4.6) is accepted over the staged programme. -/
theorem exists_staged_of_separated (hsep : Separated Ψ' Ψ A)
    (κ : Execution (direct Ψ' Ψ) A .maximal) :
    ∃ κ' : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal,
      Clause.Variant (Execution.resolvent _ A .maximal κ)
        (Execution.resolvent _ A .maximal κ') := by
  have hrep := fun κ => (Execution.rep_accepted Ψ A .maximal κ).admissible
  have hreps := fun κ => (Execution.rep_accepted Ψ A .maximal κ).solvable
  have hδ := Execution.rep_accepted (direct Ψ' Ψ) A .maximal κ
  obtain ⟨con⟩ : Nonempty (Contraction Ψ' Ψ A (Execution.rep Ψ A .maximal)
      (Execution.rep (direct Ψ' Ψ) A .maximal κ)) :=
    Contraction.nonempty hδ.admissible.nonempty
      (exists_class_of_blocks fun _ hs =>
        ⟨admissible_blockOf hδ.admissible hs, solvable_blockOf hδ.solvable hs,
          complete_blockOf_maximal (fun _ h => h) hsep hδ.admissible hδ.complete hs⟩)
  have hε : con.contracted.Accepted (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal :=
    ⟨con.admissible hδ.admissible hδ.solvable hrep hreps,
      con.solvable hδ.admissible hδ.solvable hrep hreps,
      con.complete hδ.admissible hrep hδ.complete⟩
  exact ⟨Execution.mk _ A .maximal con.contracted hε,
    (con.resolvent_variant hδ.admissible hδ.solvable hrep hreps).symm.trans
      (Execution.resolvent_mk_variant hε).symm⟩

/-- **Corollary 4.9, by expansion.** Under (L1) and (L2), the resolvent of each class of the
staged execution is a variant of the resolvent of some class of the direct execution: the class of
its expansion (Lemma 4.5). -/
theorem exists_direct_of_keepsPartners
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal) :
    ∃ κ' : Execution (direct Ψ' Ψ) A .maximal,
      Clause.Variant (Execution.resolvent _ A .maximal κ)
        (Execution.resolvent _ A .maximal κ') :=
  ⟨expandMaximal hL1 hL2 κ, (resolvent_expandMaximal hL1 hL2 κ).symm⟩

/-- **Corollary 4.9, item 1.** If the resolvent of a class of the direct execution is a variant of
the resolvent of no class of the staged execution, (Sep) fails. -/
theorem not_separated_of_direct_only {κ : Execution (direct Ψ' Ψ) A .maximal}
    (h : ∀ κ' : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal,
      ¬ Clause.Variant (Execution.resolvent _ A .maximal κ)
        (Execution.resolvent _ A .maximal κ')) :
    ¬ Separated Ψ' Ψ A := fun hsep =>
  let ⟨κ', hv⟩ := exists_staged_of_separated hsep κ
  h κ' hv

/-- **Corollary 4.9, item 2.** If the resolvent of a class of the staged execution is a variant of
the resolvent of no class of the direct execution, (L1) or (L2) fails. -/
theorem not_keepsPartners_or_not_findsPartners_of_staged_only
    {κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal}
    (h : ∀ κ' : Execution (direct Ψ' Ψ) A .maximal,
      ¬ Clause.Variant (Execution.resolvent _ A .maximal κ)
        (Execution.resolvent _ A .maximal κ')) :
    ¬ KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A ∨
      ¬ FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A := by
  refine Classical.byContradiction fun hn => ?_
  have hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A :=
    Classical.byContradiction fun h1 => hn (Or.inl h1)
  have hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A :=
    Classical.byContradiction fun h2 => hn (Or.inr h2)
  obtain ⟨κ', hv⟩ := exists_direct_of_keepsPartners hL1 hL2 κ
  exact h κ' hv

/-! ### Corollary 4.17: the ground case, on sets -/

/-- **(Sep), (H2) and (Hbr) give the same resolvents.** Propositions 4.15 and 4.16 give (L1) and
(L2) (`VariablesSeparated.keepsPartners_findsPartners`), and Corollary 4.8, item 1, the same
resolvents (`sameResolvents_maximal`). -/
theorem VariablesSeparated.sameResolvents (h : VariablesSeparated Ψ' Ψ A A)
    (hsep : Separated Ψ' Ψ A) (hin : InPieces Ψ' Ψ (Execution.rep Ψ A .maximal) A) :
    Execution.SameResolvents (direct Ψ' Ψ) A .maximal
      (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal := by
  obtain ⟨hL1, hL2⟩ := h.keepsPartners_findsPartners
    (fun κ => (Execution.rep_accepted Ψ A .maximal κ).admissible) hsep hin
  exact (sameResolvents_maximal hsep hL1 hL2).symm

/-- **Corollary 4.17, on sets** (`cor:ground`, item F44). When `Ψ` has no variables, (Sep) and
(H2) give the direct and the staged execution the same resolvents. -/
theorem Ground.sameResolvents (h : Ground Ψ) (hsep : Separated Ψ' Ψ A)
    (hin : InPieces Ψ' Ψ (Execution.rep Ψ A .maximal) A) :
    Execution.SameResolvents (direct Ψ' Ψ) A .maximal
      (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal :=
  VariablesSeparated.sameResolvents h.variablesSeparated hsep hin

/-! ### Corollary 4.17: the ground case, on counts -/

/-- **Corollary 4.17, on counts** (`cor:ground`, item F44). When `Ψ` has no variables, (Sep) and
(H2) give the direct and the staged execution the same counts, if moreover the first stage or the
direct execution has finitely many classes. Propositions 4.15 and 4.16 give (L1) and (L2), and
Corollary 4.13 the counts. -/
theorem Ground.sameCounts (h : Ground Ψ) (hsep : Separated Ψ' Ψ A)
    (hin : InPieces Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hfin : Execution.FiniteClasses Ψ A .maximal ∨
      Execution.FiniteClasses (direct Ψ' Ψ) A .maximal) :
    Execution.SameCounts (direct Ψ' Ψ) A .maximal
      (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal := by
  obtain ⟨hL1, hL2⟩ := h.keepsPartners_findsPartners
    (fun κ => (Execution.rep_accepted Ψ A .maximal κ).admissible) hsep hin
  exact (sameCounts_maximal_of_finiteClasses hsep hL1 hL2 hfin).symm

omit [DecidableEq Symbol] in
/-- Two programmes without variables, side by side, have none. -/
theorem Ground.sumElim {ι₁ : Type u} {ι₂ : Type u'} {Φ₁ : ι₁ → Clause Symbol}
    {Φ₂ : ι₂ → Clause Symbol} (h₁ : Ground Φ₁) (h₂ : Ground Φ₂) : Ground (Sum.elim Φ₁ Φ₂) := by
  rintro (i | i) p x hx ρ
  · exact h₁ i p x hx ρ
  · exact h₂ i p x hx ρ

/-- **Corollary 4.17, triples** (`cor:ground`, item F44, its last sentence). Take three programmes
`Φ₁`, `Φ₂`, `Φ₃` without variables. The right bracketing executes `Φ₂` and `Φ₃` first and keeps
`Φ₁`; the left one executes `Φ₁` and `Φ₂` first and keeps `Φ₃`. If both satisfy (Sep) and (H2)
and the union has finitely many classes, the staged executions of the two bracketings have the
same counts. -/
theorem Ground.sameCounts_bracketings {ι₁ : Type u} {ι₂ : Type u} {ι₃ : Type u}
    {Φ₁ : ι₁ → Clause Symbol} {Φ₂ : ι₂ → Clause Symbol} {Φ₃ : ι₃ → Clause Symbol}
    (h₁ : Ground Φ₁) (h₂ : Ground Φ₂) (h₃ : Ground Φ₃)
    (hsepR : Separated Φ₁ (Sum.elim Φ₂ Φ₃) A)
    (hinR : InPieces Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal) A)
    (hsepL : Separated Φ₃ (Sum.elim Φ₁ Φ₂) A)
    (hinL : InPieces Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A .maximal) A)
    (hfin : Execution.FiniteClasses (Sum.elim Φ₁ (Sum.elim Φ₂ Φ₃)) A .maximal) :
    Execution.SameCounts
      (staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal)) A .maximal
      (staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A .maximal)) A .maximal := by
  have hU := sameCounts_unions Φ₁ Φ₂ Φ₃ A .maximal
  have hR := (h₂.sumElim h₃).sameCounts hsepR hinR (Or.inr hfin)
  have hL := (h₁.sumElim h₂).sameCounts hsepL hinL (Or.inr (hU.finiteClasses_iff.1 hfin))
  exact hR.symm.trans (hU.trans hL)

/-! ### Proposition 4.21: the classification of failures, on sets -/

/-- **Proposition 4.21, first claim** (`prop:classification`). If the direct and the staged
execution do not have the same resolvents, (Sep), (L1) or (L2) fails. -/
theorem not_conditions_of_not_sameResolvents
    (h : ¬ Execution.SameResolvents (direct Ψ' Ψ) A .maximal
      (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal) :
    ¬ Separated Ψ' Ψ A ∨ ¬ KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A ∨
      ¬ FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A := by
  refine Classical.byContradiction fun hn => h ?_
  have hsep : Separated Ψ' Ψ A := Classical.byContradiction fun h0 => hn (Or.inl h0)
  have hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A :=
    Classical.byContradiction fun h1 => hn (Or.inr (Or.inl h1))
  have hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A :=
    Classical.byContradiction fun h2 => hn (Or.inr (Or.inr h2))
  exact (sameResolvents_maximal hsep hL1 hL2).symm

omit [DecidableEq Symbol] in
/-- **Proposition 4.21, case 1 (competition).** If (Sep) fails, a literal of `Ψ` with a symbol of
`A` is complementary both to a literal of `Ψ` and to a literal of `Ψ'`. -/
theorem exists_competition_of_not_separated (h : ¬ Separated Ψ' Ψ A) :
    ∃ (i : ι) (p : Nat) (a : Literal Symbol), (Ψ i)[p]? = some (.literal a) ∧ A a.symbol ∧
      HasPartner Ψ a ∧ HasPartner Ψ' a :=
  Classical.byContradiction fun hn =>
    h fun i p a hp hA hΨ hΨ' => hn ⟨i, p, a, hp, hA, hΨ, hΨ'⟩

/-- **Proposition 4.21, case 2.** Suppose that (L2) fails at the literal `s` of `Ψ'`: its symbol
is in `A` and no literal of the resolvent of a class of `Ψ` is complementary to it. Let `r`, at
position `q` of the clause `Ψ i`, be complementary to `s`. Then the first of the following that
applies holds:

* (a) `r` is complementary to a literal of `Ψ`; then it is linked at every instance of `Ψ i` in
  every accepted interaction over `Ψ`, and (Sep) fails (consumption);
* (b) no accepted interaction over `Ψ` has an instance of `Ψ i` (drop-out);
* (c) the representative of some class of `Ψ` has an instance of `Ψ i`, and in each
  representative, at each instance `n` of `Ψ i`, the occurrence of `r` is the `p`-th unlinked
  occurrence for some `p`, and the `p`-th item of the resolvent is the instance of `r` under the
  representative's unifier, which is not complementary to `s` (instantiation). -/
theorem findsPartners_failure_cases {j : ι'} {p : Nat} {s : Literal Symbol}
    (hs : (Ψ' j)[p]? = some (.literal s)) (hsA : A s.symbol)
    (hno : ¬ HasPartner (fun κ => (Execution.rep Ψ A .maximal κ).resolvent Ψ) s)
    {i : ι} {q : Nat} {r : Literal Symbol} (hr : (Ψ i)[q]? = some (.literal r))
    (hsr : s.Complementary r) :
    (HasPartner Ψ r ∧
        (∀ δ : Interaction ι, δ.Accepted Ψ A .maximal → ∀ n, δ.instances[n]? = some i →
          (⟨n, q⟩ : Occurrence) ∈ δ.endpoints) ∧
        ¬ Separated Ψ' Ψ A) ∨
      (¬ HasPartner Ψ r ∧ ∀ δ : Interaction ι, δ.Accepted Ψ A .maximal → i ∉ δ.instances) ∨
      (¬ HasPartner Ψ r ∧ (∃ κ, i ∈ (Execution.rep Ψ A .maximal κ).instances) ∧
        ∀ κ n, (Execution.rep Ψ A .maximal κ).instances[n]? = some i →
          ∃ p' : Nat, ((Execution.rep Ψ A .maximal κ).unlinked Ψ)[p']? = some ⟨n, q⟩ ∧
            ((Execution.rep Ψ A .maximal κ).resolvent Ψ)[p']? = some (.literal (r.subst fun y =>
              ((Execution.rep Ψ A .maximal κ).unifier Ψ).getD Term.var (slot n y))) ∧
            ¬ (r.subst fun y =>
              ((Execution.rep Ψ A .maximal κ).unifier Ψ).getD Term.var (slot n y)).Complementary
                s) := by
  have hrA : A r.symbol := hsr.2.1 ▸ hsA
  have hlit : ∀ {δ : Interaction ι} {n : Nat}, δ.instances[n]? = some i →
      δ.literal Ψ ⟨n, q⟩ = some r := fun hn => literal_eq_some.2 (item_eq_some.2 ⟨i, hn, hr⟩)
  by_cases hΨ : HasPartner Ψ r
  · exact Or.inl ⟨hΨ, fun δ hδ n hn => hδ.complete _ r (hlit hn) ⟨hrA, hΨ⟩,
      fun hsep => hsep i q r hr hrA hΨ ⟨j, p, s, hs, hsr.symm⟩⟩
  by_cases hdrop : ∀ δ : Interaction ι, δ.Accepted Ψ A .maximal → i ∉ δ.instances
  · exact Or.inr (Or.inl ⟨hΨ, hdrop⟩)
  refine Or.inr (Or.inr ⟨hΨ, ?_, fun κ n hn => ?_⟩)
  · obtain ⟨δ, hδ, hi⟩ : ∃ δ : Interaction ι, δ.Accepted Ψ A .maximal ∧ i ∈ δ.instances :=
      Classical.byContradiction fun hne => hdrop fun δ hδ hi => hne ⟨δ, hδ, hi⟩
    exact exists_rep_of_mem_instances hδ hi
  have hun : (⟨n, q⟩ : Occurrence) ∈ (Execution.rep Ψ A .maximal κ).unlinked Ψ := by
    refine mem_unlinked.2 ⟨mem_occurrences_of_item_eq_some (literal_eq_some.1 (hlit hn)),
      fun he => ?_⟩
    obtain ⟨a, ha, -, ha'⟩ :=
      (Execution.rep_accepted Ψ A .maximal κ).admissible.hasPartner_of_mem_endpoints he
    rw [hlit hn] at ha
    cases ha
    exact hΨ ha'
  obtain ⟨p', hp'⟩ := List.mem_iff_getElem?.1 hun
  have hres := getElem?_resolventWith_literal
    (μ := ((Execution.rep Ψ A .maximal κ).unifier Ψ).getD Term.var) hp' (hlit hn)
  exact ⟨p', hp', hres, fun hc => hno ⟨κ, p', _, hres, hc.symm⟩⟩

/-- **Proposition 4.21, case 3 (instantiation).** If (L1) fails, then at the `p`-th unlinked
occurrence of some piece, the literal `r` there has a symbol of `C` and is complementary to a
literal of `Ψ'`, while the `p`-th item of the piece's resolvent, the instance of `r` under the
piece's unifier, is complementary to none. -/
theorem exists_instantiation_of_not_keepsPartners {K : Type w} {rep : K → Interaction ι}
    {C : Symbol → Prop} (h : ¬ KeepsPartners Ψ' Ψ rep C) :
    ∃ (k : K) (p : Nat) (u : Occurrence) (r : Literal Symbol), ((rep k).unlinked Ψ)[p]? = some u ∧
      (rep k).literal Ψ u = some r ∧
      ((rep k).resolvent Ψ)[p]? = some (.literal
        (r.subst fun y => ((rep k).unifier Ψ).getD Term.var (slot u.inst y))) ∧
      C r.symbol ∧ HasPartner Ψ' r ∧
      ¬ HasPartner Ψ' (r.subst fun y => ((rep k).unifier Ψ).getD Term.var (slot u.inst y)) := by
  refine Classical.byContradiction fun hn => h fun k p u r a hu hr ha hC hr' => ?_
  have hres := getElem?_resolventWith_literal (μ := ((rep k).unifier Ψ).getD Term.var) hu hr
  have hra : a = r.subst fun y => ((rep k).unifier Ψ).getD Term.var (slot u.inst y) :=
    Item.literal.inj (Option.some.inj (ha.symm.trans hres))
  subst hra
  exact Classical.byContradiction fun hno => hn ⟨k, p, u, r, hu, hr, ha, hC, hr', hno⟩

/-! ### Proposition 4.21: the classification of failures, on counts -/

/-- **Proposition 4.21, last claim** (`prop:classification`). Under (Sep), (L1) and (L2), if the
direct and the staged execution do not have the same counts, (Rig) fails: some class of `Ψ`, the
clause of an instance of an accepted interaction over the staged programme, has a representative
with a self-isomorphism that moves the instance of an unlinked occurrence (witness symmetry). That
representative is not a tree, and neither the first stage nor the direct execution has finitely
many classes. -/
theorem exists_symmetry_of_not_sameCounts (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (h : ¬ Execution.SameCounts (direct Ψ' Ψ) A .maximal
      (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal) :
    (∃ κ : Execution Ψ A .maximal,
      (∃ ε : Interaction (ι' ⊕ Execution Ψ A .maximal),
        ε.Accepted (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal ∧
          Sum.inr κ ∈ ε.instances) ∧
      (∃ (e : Iso (Execution.rep Ψ A .maximal κ) (Execution.rep Ψ A .maximal κ)) (u : Occurrence),
        u ∈ (Execution.rep Ψ A .maximal κ).unlinked Ψ ∧ e.toFun u.inst ≠ u.inst) ∧
      ¬ (Execution.rep Ψ A .maximal κ).IsTree) ∧
    ¬ Execution.FiniteClasses Ψ A .maximal ∧
      ¬ Execution.FiniteClasses (direct Ψ' Ψ) A .maximal := by
  have hrig : ¬ Rigid Ψ' Ψ (Execution.rep Ψ A .maximal) A .maximal :=
    fun hr => h (sameCounts_maximal hsep hL1 hL2 hr).symm
  refine ⟨Classical.byContradiction fun hno => hrig fun κ hκ e u hu => ?_,
    fun hf => hrig (Rigid.of_finiteClasses hf),
    fun hf => hrig (Rigid.of_finiteClasses_direct_maximal hL1 hL2 hf)⟩
  refine Classical.byContradiction fun hmove => hno ⟨κ, hκ, ⟨e, u, hu, hmove⟩, fun ht => ?_⟩
  exact hmove (Iso.toFun_eq_self_of_isTree (Execution.rep_accepted Ψ A .maximal κ).admissible ht
    e u.inst (inst_lt_of_mem_unlinked hu))

end Readings

end Staging

end TranscendentalSyntax
