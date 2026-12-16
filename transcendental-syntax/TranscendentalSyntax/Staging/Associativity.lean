import TranscendentalSyntax.Staging.Counting
import TranscendentalSyntax.Staging.FiniteCase
import TranscendentalSyntax.Staging.Instantiation
import TranscendentalSyntax.Staging.MaximalStaging
import TranscendentalSyntax.Staging.RenamingStages
import TranscendentalSyntax.Staging.Rigidity
import TranscendentalSyntax.Execution.Readings
import TranscendentalSyntax.Execution.Reindexing

/-!
# Associativity: the two bracketings of three programmes

Take three programmes `Φ₁`, `Φ₂` and `Φ₃`. The **right bracketing** executes `Φ₂` and `Φ₃` first
and keeps `Φ₁` as the rest; the **left bracketing** executes `Φ₁` and `Φ₂` first and keeps `Φ₃`.
Their unions, `direct Φ₁ (Sum.elim Φ₂ Φ₃)` and `direct Φ₃ (Sum.elim Φ₁ Φ₂)`, are one programme
presented in two ways (`bracketingCorrespondence`), so they have the same counts
(`sameCounts_unions`). Associativity compares the two staged executions,
`staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A c₁)` and
`staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A' c₁)`, both on the second-stage
symbols `C`.

* **Associativity from faithfulness.** A bracketing is faithful for a reading when its staged and
  direct executions agree in that reading. If both bracketings are faithful, the two staged
  executions agree (`sameResolvents_bracketings_of_faithful`,
  `sameCounts_bracketings_of_faithful`). If one of them is faithful, the staged executions agree
  exactly when the other one is faithful (`sameResolvents_bracketings_iff_left`,
  `sameResolvents_bracketings_iff_right`, `sameCounts_bracketings_iff_left`,
  `sameCounts_bracketings_iff_right`). This holds for any pieces and any completion.
* **The conditions** (`ConditionsHold Ψ' Ψ A C`): `A ⊆ C`, (Sep) on `A`, and (L1\*) and (L2) on
  `C`, for the first part `Ψ`, structurally maximal on `A`, and the rest `Ψ'`, with the second
  stage structurally maximal on `C` (`Staging/MaximalStaging.lean`). Under them:
  * the bracketing is faithful on sets (`ConditionsHold.sameResolvents`), and on counts under
    (Rig) (`ConditionsHold.sameCounts`);
  * (Rig) holds when the direct execution has finitely many classes
    (`ConditionsHold.rigid_of_finiteClasses_direct`), so the bracketing is faithful on counts when
    the first stage or the direct execution has finitely many classes
    (`ConditionsHold.sameCounts_of_finiteClasses`);
  * with no hypothesis on classes, the staged execution has finitely many classes exactly when the
    direct one has (`ConditionsHold.finiteClasses_iff`), and exactly one class exactly when the
    direct one has (`ConditionsHold.oneClass_iff`).

  With `A = C`, (Sep), (L1) and (L2) give the conditions (`ConditionsHold.of_keepsPartners`), so
  (Sep), (H2) and (Inst) do (`ConditionsHold.of_keepsEachPartner`). (H2) follows from
  normalisation, every clause of the first part being the clause of an instance of an accepted
  interaction (`inPieces_of_everyClauseInClass`). (Sep) follows when each literal of the union
  with a symbol of `A` has at most one partner (`AtMostOnePartner.separated`), so at most one
  partner, normalisation and (Inst) give the conditions (`ConditionsHold.of_atMostOnePartner`).
  At most one partner passes from the union of the right bracketing to that of the left one
  (`AtMostOnePartner.bracketing`). (Inst) follows from (Hbr), the separation of variables
  (`VariablesSeparated.keepsEachPartner`, the paper's Proposition 4.16).
* **Associativity under the conditions for both bracketings**: on sets
  (`sameResolvents_bracketings`), on counts under (Rig) for both (`sameCounts_bracketings`), and
  on counts when the union has finitely many classes (`sameCounts_bracketings_of_finiteClasses`).
  The staged executions have finitely many classes together (`finiteClasses_bracketings_iff`),
  and exactly one class together (`oneClass_bracketings_iff`). With every stage on the same
  symbols `A`, under (Sep), (H2) and (Inst) for both bracketings:
  `sameResolvents_bracketings_of_keepsEachPartner` and
  `sameCounts_bracketings_of_keepsEachPartner`. **Item F30 restated**: under at most one partner
  in the union, normalisation of both first parts and (Inst) for both bracketings
  (`sameResolvents_bracketings_of_atMostOnePartner`, and on counts when the union has finitely
  many classes, `sameCounts_bracketings_of_atMostOnePartner`). Item F30 with the old library's
  hypothesis, a located linear union, is in `Staging/Locations.lean`.
* **Associativity under closure**, when the symbols executed first in each bracketing are private
  to its rest: on sets with no other condition (`sameResolvents_bracketings_closed`), and on
  counts when the union has finitely many classes
  (`sameCounts_bracketings_closed_of_finiteClasses`).

The tests ⊥fin and ⊥1 under the two bracketings, the trefoil property and the adjunction, are in
`Sources/Tests/Trefoil.lean`.

Sources.
* ES2022's Theorem 5.20 (associativity), as the paper quotes it in its subsection on bracketings
  (`sec:bracketings`): "For constellations Φ₁, Φ₂ and Φ₃ such that Φ₁ ⋒_A Φ₂ ⋒_A Φ₃ = ∅, we have:
  Ex_A(Φ₁ ⊎ Ex_A(Φ₂ ⊎ Φ₃)) = Ex_A(Ex_A(Φ₁ ⊎ Φ₂) ⊎ Φ₃)". The paper goes on: "Its left side is the
  staged execution of the right bracketing, Ψ = Φ₂ ⊎ Φ₃ and Ψ' = Φ₁; its right side is that of the
  left bracketing, Ψ = Φ₁ ⊎ Φ₂ and Ψ' = Φ₃. Both bracketings have the same union, Ex(Φ₁ ⊎ Φ₂ ⊎
  Φ₃). So associativity holds when both bracketings are faithful, and fails when exactly one of
  them is." Faithfulness is defined in the paper's Definition 3.1 (`def:bracketing`). ES2022's
  premise is not used here.
* Item F30 of the paper's appendix on Lean declarations: the old library's associativity for
  colour-separated linear pairs, `Locations.LinearPair.executionAssoc_entries` on sets and
  `Locations.LinearPair.executionAssoc_presentationEquivalent` on counts when the union has
  finitely many classes, with every stage on one selection. Its hypothesis,
  `Locations.LinearPair` on the union, is `LocatedLinear` in `Staging/Locations.lean`, which
  proves item F30 under it. The paper's subsection on the relation to the library
  (`sec:library-relation`) sketches how Corollary 4.8, items 1 and 3, subsume these results:
  "Colour separation with at most one partner supplies (Sep); locatedness supplies (Inst), hence
  (L1); with at most one partner and finite support, its renaming links give normalisation, hence
  (L2) by Proposition 4.15; and finitely many classes supply (Rig)." Here at most one partner
  alone gives (Sep): a literal with partners in both parts would have two
  (`AtMostOnePartner.separated`). Normalisation gives (H2), hence (L1) and (L2) with (Sep) and
  (Inst) (`inPieces_of_everyClauseInClass`, `ConditionsHold.of_keepsEachPartner`). Finitely many
  classes of the union give (Rig) (`ConditionsHold.rigid_of_finiteClasses_direct`). That
  locatedness gives (Inst), and that at most one partner, locatedness and finitely many clauses
  give normalisation, are proved in `Staging/Locations.lean`.
* The paper's Corollary 4.8 (`cor:surjection`, item F38), items 1 and 3; Proposition 4.12
  (`prop:rig-finite`, item F41), item 2; Corollary 4.13 (`cor:finite`, item F42); and
  Proposition 4.15 (`prop:instantiation`, item F43). The paper states them for its star
  bracketing, with every symbol selected; here the first stage is on `A ⊆ C`.
* The design note (`docs/reconstruction.md`), §4.2, item 2: "Closure composes."
-/

namespace TranscendentalSyntax

universe u u' u₁ u₂ u₃ w w' v

namespace Staging

open Interaction

variable {Symbol : Type v}

/-! ### The conditions -/

section Conditions

variable {ι : Type u} {ι' : Type u'}

/-- **Normalisation gives (H2).** If every clause of `Ψ` is the clause of an instance of an
interaction accepted on `A` under structural maximality, then every clause of `Ψ` is the clause of
an instance of the representative of some class, so (H2) holds for every rest and every set of
second-stage symbols. -/
theorem inPieces_of_everyClauseInClass {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
    {A C : Symbol → Prop} (h : EveryClauseInClass Ψ A) :
    InPieces Ψ' Ψ (Execution.rep Ψ A .maximal) C :=
  fun i _ _ _ _ _ => h.exists_rep i

/-- **At most one partner on `A`**: a literal of `P` with a symbol of `A` is complementary to the
literal at one place of `P` at most, one clause and one position. -/
def AtMostOnePartner (P : ι → Clause Symbol) (A : Symbol → Prop) : Prop :=
  ∀ i (p : Nat) a j (q : Nat) b j' (q' : Nat) b', (P i)[p]? = some (.literal a) → A a.symbol →
    (P j)[q]? = some (.literal b) → (P j')[q']? = some (.literal b') → a.Complementary b →
      a.Complementary b' → j = j' ∧ q = q'

/-- **At most one partner passes to a reindexing** by a one-to-one map of clauses. -/
theorem AtMostOnePartner.of_injective {P : ι → Clause Symbol} {Q : ι' → Clause Symbol}
    {A : Symbol → Prop} (h : AtMostOnePartner Q A) {e : ι → ι'} (he : Function.Injective e)
    (hPQ : ∀ i, Q (e i) = P i) : AtMostOnePartner P A := by
  intro i p a j q b j' q' b' hp hA hb hb' hab hab'
  rw [← hPQ] at hp hb hb'
  obtain ⟨hj, hq⟩ := h (e i) p a (e j) q b (e j') q' b' hp hA hb hb' hab hab'
  exact ⟨he hj, hq⟩

/-- **At most one partner in the union gives (Sep)**: a literal of the first part with a
complementary literal in the first part and one in the rest would have two. -/
theorem AtMostOnePartner.separated {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
    {A : Symbol → Prop} (h : AtMostOnePartner (direct Ψ' Ψ) A) : Separated Ψ' Ψ A := by
  rintro i p a hp hA ⟨j, q, b, hb, hab⟩ ⟨j', q', b', hb', hab'⟩
  cases (h (.inr i) p a (.inr j) q b (.inl j') q' b' hp hA hb hb' hab hab').1

variable [DecidableEq Symbol]

/-- **The conditions of staging with `A ⊆ C`.** The first part `Ψ` is executed first, structurally
maximal on `A`; the second stage, on the rest `Ψ'` next to the resolvents, is structurally
maximal on `C`. The conditions are `A ⊆ C`, (Sep) on `A`, and (L1\*) and (L2) on `C`. -/
structure ConditionsHold (Ψ' : ι' → Clause Symbol) (Ψ : ι → Clause Symbol)
    (A C : Symbol → Prop) : Prop where
  /-- The first-stage symbols are second-stage symbols. -/
  subset : ∀ x, A x → C x
  /-- (Sep) on `A`. -/
  separated : Separated Ψ' Ψ A
  /-- (L1\*) on `C`. -/
  keepsPartners : KeepsDirectPartners Ψ' Ψ (Execution.rep Ψ A .maximal) C
  /-- (L2) on `C`. -/
  findsPartners : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) C

namespace ConditionsHold

variable {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol} {A C : Symbol → Prop}

/-- **Corollary 4.8, item 1, with `A ⊆ C`**: under the conditions, the bracketing is faithful on
sets. -/
theorem sameResolvents (h : ConditionsHold Ψ' Ψ A C) :
    Execution.SameResolvents (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) C .maximal
      (direct Ψ' Ψ) C .maximal :=
  sameResolvents_of_keepsDirectPartners h.subset h.separated h.keepsPartners h.findsPartners

/-- **Corollary 4.8, item 3, with `A ⊆ C`**: under the conditions and (Rig) on `C`, the bracketing
is faithful on counts. -/
theorem sameCounts (h : ConditionsHold Ψ' Ψ A C)
    (hrig : Rigid Ψ' Ψ (Execution.rep Ψ A .maximal) C .maximal) :
    Execution.SameCounts (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) C .maximal
      (direct Ψ' Ψ) C .maximal :=
  sameCounts_of_keepsDirectPartners h.subset h.separated h.keepsPartners h.findsPartners hrig

/-- **Proposition 4.12, item 2, with `A ⊆ C`.** Under the conditions, if the direct execution has
finitely many classes, (Rig) holds: expansion keeps interactions accepted, and an accepted
interaction of an execution with finitely many classes is a tree. -/
theorem rigid_of_finiteClasses_direct (h : ConditionsHold Ψ' Ψ A C)
    (hU : Execution.FiniteClasses (direct Ψ' Ψ) C .maximal) :
    Rigid Ψ' Ψ (Execution.rep Ψ A .maximal) C .maximal :=
  Rigid.of_finiteClasses_direct (fun κ => (Execution.rep_accepted Ψ A .maximal κ).admissible)
    (fun _ hε => accepted_expand_of_keepsDirectPartners h.subset h.keepsPartners h.findsPartners
      (fun κ => (Execution.rep_accepted Ψ A .maximal κ).admissible)
      (fun κ => (Execution.rep_accepted Ψ A .maximal κ).solvable) hε) hU

/-- **Corollary 4.13 with `A ⊆ C`.** Under the conditions, when the first stage or the direct
execution has finitely many classes, the bracketing is faithful on counts. -/
theorem sameCounts_of_finiteClasses (h : ConditionsHold Ψ' Ψ A C)
    (hfin : Execution.FiniteClasses Ψ A .maximal ∨
      Execution.FiniteClasses (direct Ψ' Ψ) C .maximal) :
    Execution.SameCounts (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) C .maximal
      (direct Ψ' Ψ) C .maximal :=
  h.sameCounts (hfin.elim Rigid.of_finiteClasses h.rigid_of_finiteClasses_direct)

/-- **Finitely many classes under staging, with `A ⊆ C`.** Under the conditions, the staged
execution has finitely many classes exactly when the direct one has. From the staged side,
expansion is onto; from the direct side, (Rig) holds and the counts agree. -/
theorem finiteClasses_iff (h : ConditionsHold Ψ' Ψ A C) :
    Execution.FiniteClasses (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) C .maximal ↔
      Execution.FiniteClasses (direct Ψ' Ψ) C .maximal :=
  ⟨Execution.FiniteClasses.of_surjective _
      (expandMaximalOn_surjective h.subset h.separated h.keepsPartners h.findsPartners),
    fun hU => (h.sameCounts_of_finiteClasses (Or.inr hU)).finiteClasses_iff.2 hU⟩

/-- **Exactly one class under staging, with `A ⊆ C`.** Under the conditions, the staged execution
has exactly one class exactly when the direct one has. -/
theorem oneClass_iff (h : ConditionsHold Ψ' Ψ A C) :
    Execution.OneClass (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) C .maximal ↔
      Execution.OneClass (direct Ψ' Ψ) C .maximal := by
  refine ⟨Execution.OneClass.of_surjective _
    (expandMaximalOn_surjective h.subset h.separated h.keepsPartners h.findsPartners),
    fun hU => ?_⟩
  have hfin : Execution.FiniteClasses (direct Ψ' Ψ) C .maximal := by
    obtain ⟨δ, -, hall⟩ := hU
    exact ⟨[δ], fun δ' hδ' => ⟨δ, List.mem_singleton_self _, (hall δ' hδ').symm⟩⟩
  exact (h.sameCounts_of_finiteClasses (Or.inr hfin)).oneClass_iff.2 hU

/-- **With `A = C`, (Sep), (L1) and (L2) give the conditions**: there (L1\*) is (L1)
(`keepsDirectPartners_iff_keepsPartners`). -/
theorem of_keepsPartners (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) : ConditionsHold Ψ' Ψ A A :=
  ⟨fun _ hx => hx, hsep,
    (keepsDirectPartners_iff_keepsPartners (fun _ hx => hx)
      fun κ => (Execution.rep_accepted Ψ A .maximal κ).complete).2 hL1, hL2⟩

/-- **With `A = C`, (Sep), (H2) and (Inst) give the conditions**, by Proposition 4.15
(`keepsPartners_findsPartners_of_keepsEachPartner`). -/
theorem of_keepsEachPartner (hsep : Separated Ψ' Ψ A)
    (hin : InPieces Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hinst : KeepsEachPartner Ψ' Ψ (Execution.rep Ψ A .maximal) A) : ConditionsHold Ψ' Ψ A A :=
  have h := keepsPartners_findsPartners_of_keepsEachPartner
    (fun κ => (Execution.rep_accepted Ψ A .maximal κ).admissible) hsep hin hinst
  of_keepsPartners hsep h.1 h.2

/-- **With `A = C`, at most one partner in the union, normalisation and (Inst) give the
conditions**: at most one partner gives (Sep) (`AtMostOnePartner.separated`), and normalisation
gives (H2) (`inPieces_of_everyClauseInClass`). -/
theorem of_atMostOnePartner (h : AtMostOnePartner (direct Ψ' Ψ) A)
    (hnorm : EveryClauseInClass Ψ A)
    (hinst : KeepsEachPartner Ψ' Ψ (Execution.rep Ψ A .maximal) A) : ConditionsHold Ψ' Ψ A A :=
  of_keepsEachPartner h.separated (inPieces_of_everyClauseInClass hnorm) hinst

end ConditionsHold

end Conditions

/-! ### Three programmes -/

section Triples

variable {ι₁ : Type u₁} {ι₂ : Type u₂} {ι₃ : Type u₃} [DecidableEq Symbol]

/-- **The unions of the two bracketings correspond**: `Φ₁` next to `Φ₂` and `Φ₃`, and `Φ₃` next to
`Φ₁` and `Φ₂`, are one programme with its clauses indexed in two ways. -/
def bracketingCorrespondence (Φ₁ : ι₁ → Clause Symbol) (Φ₂ : ι₂ → Clause Symbol)
    (Φ₃ : ι₃ → Clause Symbol) (C : Symbol → Prop) (c : Completion) :
    Execution.Correspondence (direct Φ₁ (Sum.elim Φ₂ Φ₃)) (direct Φ₃ (Sum.elim Φ₁ Φ₂)) C c :=
  Execution.Correspondence.reindex (P := direct Φ₁ (Sum.elim Φ₂ Φ₃))
    (Q := direct Φ₃ (Sum.elim Φ₁ Φ₂))
    (Sum.elim (fun i => .inr (.inl i)) (Sum.elim (fun i => .inr (.inr i)) Sum.inl))
    (Sum.elim (fun i => .inr (.inr i)) (Sum.elim Sum.inl fun i => .inr (.inl i)))
    (by rintro (i | i | i) <;> rfl) (by rintro (i | i | i) <;> rfl)
    (by rintro (i | i | i) <;> rfl) C c

/-- **The unions of the two bracketings have the same counts.** -/
theorem sameCounts_unions (Φ₁ : ι₁ → Clause Symbol) (Φ₂ : ι₂ → Clause Symbol)
    (Φ₃ : ι₃ → Clause Symbol) (C : Symbol → Prop) (c : Completion) :
    Execution.SameCounts (direct Φ₁ (Sum.elim Φ₂ Φ₃)) C c (direct Φ₃ (Sum.elim Φ₁ Φ₂)) C c :=
  let E := bracketingCorrespondence Φ₁ Φ₂ Φ₃ C c
  Execution.sameCounts_iff_exists_bijective.2 ⟨E.execution, E.execution_injective,
    E.execution_surjective, fun κ => (E.resolvent_execution κ).symm⟩

variable {Φ₁ : ι₁ → Clause Symbol} {Φ₂ : ι₂ → Clause Symbol} {Φ₃ : ι₃ → Clause Symbol}

omit [DecidableEq Symbol] in
/-- **At most one partner passes from one union to the other**: from the union of the right
bracketing to that of the left one. -/
theorem AtMostOnePartner.bracketing {A : Symbol → Prop}
    (h : AtMostOnePartner (direct Φ₁ (Sum.elim Φ₂ Φ₃)) A) :
    AtMostOnePartner (direct Φ₃ (Sum.elim Φ₁ Φ₂)) A := by
  refine h.of_injective
    (e := Sum.elim (fun i => .inr (.inr i)) (Sum.elim Sum.inl fun i => .inr (.inl i)))
    ?_ (by rintro (i | i | i) <;> rfl)
  rintro (x | x | x) (y | y | y) hxy <;> simp_all

/-! #### Associativity from faithfulness -/

section Faithful

variable {K : Type w} {K' : Type w'} {rep : K → Interaction (ι₂ ⊕ ι₃)}
  {rep' : K' → Interaction (ι₁ ⊕ ι₂)} {C : Symbol → Prop} {c : Completion}

/-- **Associativity on sets when both bracketings are faithful on sets.** For any pieces `rep` of
the right bracketing and `rep'` of the left one, and any completion: if each staged execution has
the same resolvents as its union, the two staged executions have the same resolvents. -/
theorem sameResolvents_bracketings_of_faithful
    (hR : Execution.SameResolvents (staged Φ₁ (Sum.elim Φ₂ Φ₃) rep) C c
      (direct Φ₁ (Sum.elim Φ₂ Φ₃)) C c)
    (hL : Execution.SameResolvents (staged Φ₃ (Sum.elim Φ₁ Φ₂) rep') C c
      (direct Φ₃ (Sum.elim Φ₁ Φ₂)) C c) :
    Execution.SameResolvents (staged Φ₁ (Sum.elim Φ₂ Φ₃) rep) C c
      (staged Φ₃ (Sum.elim Φ₁ Φ₂) rep') C c :=
  hR.trans ((sameCounts_unions Φ₁ Φ₂ Φ₃ C c).sameResolvents.trans hL.symm)

/-- **When the right bracketing is faithful on sets, associativity on sets is the faithfulness of
the left one.** So associativity fails when exactly one bracketing is faithful. -/
theorem sameResolvents_bracketings_iff_left
    (hR : Execution.SameResolvents (staged Φ₁ (Sum.elim Φ₂ Φ₃) rep) C c
      (direct Φ₁ (Sum.elim Φ₂ Φ₃)) C c) :
    Execution.SameResolvents (staged Φ₁ (Sum.elim Φ₂ Φ₃) rep) C c
        (staged Φ₃ (Sum.elim Φ₁ Φ₂) rep') C c ↔
      Execution.SameResolvents (staged Φ₃ (Sum.elim Φ₁ Φ₂) rep') C c
        (direct Φ₃ (Sum.elim Φ₁ Φ₂)) C c :=
  ⟨fun h => h.symm.trans (hR.trans (sameCounts_unions Φ₁ Φ₂ Φ₃ C c).sameResolvents),
    sameResolvents_bracketings_of_faithful hR⟩

/-- **When the left bracketing is faithful on sets, associativity on sets is the faithfulness of
the right one.** -/
theorem sameResolvents_bracketings_iff_right
    (hL : Execution.SameResolvents (staged Φ₃ (Sum.elim Φ₁ Φ₂) rep') C c
      (direct Φ₃ (Sum.elim Φ₁ Φ₂)) C c) :
    Execution.SameResolvents (staged Φ₁ (Sum.elim Φ₂ Φ₃) rep) C c
        (staged Φ₃ (Sum.elim Φ₁ Φ₂) rep') C c ↔
      Execution.SameResolvents (staged Φ₁ (Sum.elim Φ₂ Φ₃) rep) C c
        (direct Φ₁ (Sum.elim Φ₂ Φ₃)) C c :=
  ⟨fun h => h.trans (hL.trans (sameCounts_unions Φ₁ Φ₂ Φ₃ C c).sameResolvents.symm),
    fun hR => sameResolvents_bracketings_of_faithful hR hL⟩

/-- **Associativity on counts when both bracketings are faithful on counts.** -/
theorem sameCounts_bracketings_of_faithful
    (hR : Execution.SameCounts (staged Φ₁ (Sum.elim Φ₂ Φ₃) rep) C c
      (direct Φ₁ (Sum.elim Φ₂ Φ₃)) C c)
    (hL : Execution.SameCounts (staged Φ₃ (Sum.elim Φ₁ Φ₂) rep') C c
      (direct Φ₃ (Sum.elim Φ₁ Φ₂)) C c) :
    Execution.SameCounts (staged Φ₁ (Sum.elim Φ₂ Φ₃) rep) C c
      (staged Φ₃ (Sum.elim Φ₁ Φ₂) rep') C c :=
  hR.trans ((sameCounts_unions Φ₁ Φ₂ Φ₃ C c).trans hL.symm)

/-- **When the right bracketing is faithful on counts, associativity on counts is the faithfulness
of the left one.** -/
theorem sameCounts_bracketings_iff_left
    (hR : Execution.SameCounts (staged Φ₁ (Sum.elim Φ₂ Φ₃) rep) C c
      (direct Φ₁ (Sum.elim Φ₂ Φ₃)) C c) :
    Execution.SameCounts (staged Φ₁ (Sum.elim Φ₂ Φ₃) rep) C c
        (staged Φ₃ (Sum.elim Φ₁ Φ₂) rep') C c ↔
      Execution.SameCounts (staged Φ₃ (Sum.elim Φ₁ Φ₂) rep') C c
        (direct Φ₃ (Sum.elim Φ₁ Φ₂)) C c :=
  ⟨fun h => h.symm.trans (hR.trans (sameCounts_unions Φ₁ Φ₂ Φ₃ C c)),
    sameCounts_bracketings_of_faithful hR⟩

/-- **When the left bracketing is faithful on counts, associativity on counts is the faithfulness
of the right one.** -/
theorem sameCounts_bracketings_iff_right
    (hL : Execution.SameCounts (staged Φ₃ (Sum.elim Φ₁ Φ₂) rep') C c
      (direct Φ₃ (Sum.elim Φ₁ Φ₂)) C c) :
    Execution.SameCounts (staged Φ₁ (Sum.elim Φ₂ Φ₃) rep) C c
        (staged Φ₃ (Sum.elim Φ₁ Φ₂) rep') C c ↔
      Execution.SameCounts (staged Φ₁ (Sum.elim Φ₂ Φ₃) rep) C c
        (direct Φ₁ (Sum.elim Φ₂ Φ₃)) C c :=
  ⟨fun h => h.trans (hL.trans (sameCounts_unions Φ₁ Φ₂ Φ₃ C c).symm),
    fun hR => sameCounts_bracketings_of_faithful hR hL⟩

end Faithful

/-! #### Structural maximality -/

section Maximal

variable {A A' C : Symbol → Prop}

/-- **Associativity on sets.** If the conditions hold for the right bracketing, with first-stage
symbols `A`, and for the left one, with first-stage symbols `A'`, the staged executions of the two
bracketings on `C` have the same resolvents. -/
theorem sameResolvents_bracketings (hR : ConditionsHold Φ₁ (Sum.elim Φ₂ Φ₃) A C)
    (hL : ConditionsHold Φ₃ (Sum.elim Φ₁ Φ₂) A' C) :
    Execution.SameResolvents
      (staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal)) C .maximal
      (staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A' .maximal)) C .maximal :=
  sameResolvents_bracketings_of_faithful hR.sameResolvents hL.sameResolvents

/-- **Associativity on counts under (Rig)** for both bracketings, with the conditions for both. -/
theorem sameCounts_bracketings (hR : ConditionsHold Φ₁ (Sum.elim Φ₂ Φ₃) A C)
    (hL : ConditionsHold Φ₃ (Sum.elim Φ₁ Φ₂) A' C)
    (hrigR : Rigid Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal) C .maximal)
    (hrigL : Rigid Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A' .maximal) C .maximal) :
    Execution.SameCounts
      (staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal)) C .maximal
      (staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A' .maximal)) C .maximal :=
  sameCounts_bracketings_of_faithful (hR.sameCounts hrigR) (hL.sameCounts hrigL)

/-- **Associativity on counts when the union has finitely many classes**, with the conditions for
both bracketings. -/
theorem sameCounts_bracketings_of_finiteClasses (hR : ConditionsHold Φ₁ (Sum.elim Φ₂ Φ₃) A C)
    (hL : ConditionsHold Φ₃ (Sum.elim Φ₁ Φ₂) A' C)
    (hU : Execution.FiniteClasses (direct Φ₁ (Sum.elim Φ₂ Φ₃)) C .maximal) :
    Execution.SameCounts
      (staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal)) C .maximal
      (staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A' .maximal)) C .maximal :=
  sameCounts_bracketings_of_faithful (hR.sameCounts_of_finiteClasses (Or.inr hU))
    (hL.sameCounts_of_finiteClasses
      (Or.inr ((sameCounts_unions Φ₁ Φ₂ Φ₃ C .maximal).finiteClasses_iff.1 hU)))

/-- **The staged executions of the two bracketings have finitely many classes together**, with the
conditions for both and no hypothesis on classes. -/
theorem finiteClasses_bracketings_iff (hR : ConditionsHold Φ₁ (Sum.elim Φ₂ Φ₃) A C)
    (hL : ConditionsHold Φ₃ (Sum.elim Φ₁ Φ₂) A' C) :
    Execution.FiniteClasses
        (staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal)) C .maximal ↔
      Execution.FiniteClasses
        (staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A' .maximal)) C .maximal :=
  hR.finiteClasses_iff.trans
    ((sameCounts_unions Φ₁ Φ₂ Φ₃ C .maximal).finiteClasses_iff.trans hL.finiteClasses_iff.symm)

/-- **The staged executions of the two bracketings have exactly one class together**, with the
conditions for both and no hypothesis on classes. -/
theorem oneClass_bracketings_iff (hR : ConditionsHold Φ₁ (Sum.elim Φ₂ Φ₃) A C)
    (hL : ConditionsHold Φ₃ (Sum.elim Φ₁ Φ₂) A' C) :
    Execution.OneClass
        (staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal)) C .maximal ↔
      Execution.OneClass
        (staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A' .maximal)) C .maximal :=
  hR.oneClass_iff.trans
    ((sameCounts_unions Φ₁ Φ₂ Φ₃ C .maximal).oneClass_iff.trans hL.oneClass_iff.symm)

/-- **Associativity on sets, with every stage on the same symbols `A`**, under (Sep), (H2) and
(Inst) for both bracketings. This is item F30 on sets, with the old library's hypothesis on
located linear pairs replaced by the conditions the paper's sketch derives from it. -/
theorem sameResolvents_bracketings_of_keepsEachPartner
    (hsepR : Separated Φ₁ (Sum.elim Φ₂ Φ₃) A)
    (hinR : InPieces Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal) A)
    (hinstR :
      KeepsEachPartner Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal) A)
    (hsepL : Separated Φ₃ (Sum.elim Φ₁ Φ₂) A)
    (hinL : InPieces Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A .maximal) A)
    (hinstL :
      KeepsEachPartner Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A .maximal) A) :
    Execution.SameResolvents
      (staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal)) A .maximal
      (staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A .maximal)) A .maximal :=
  sameResolvents_bracketings (.of_keepsEachPartner hsepR hinR hinstR)
    (.of_keepsEachPartner hsepL hinL hinstL)

/-- **Associativity on counts, with every stage on the same symbols `A`**, under (Sep), (H2) and
(Inst) for both bracketings, when the union has finitely many classes. This is item F30 on counts,
with the same replacement of hypotheses. -/
theorem sameCounts_bracketings_of_keepsEachPartner
    (hsepR : Separated Φ₁ (Sum.elim Φ₂ Φ₃) A)
    (hinR : InPieces Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal) A)
    (hinstR :
      KeepsEachPartner Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal) A)
    (hsepL : Separated Φ₃ (Sum.elim Φ₁ Φ₂) A)
    (hinL : InPieces Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A .maximal) A)
    (hinstL :
      KeepsEachPartner Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A .maximal) A)
    (hU : Execution.FiniteClasses (direct Φ₁ (Sum.elim Φ₂ Φ₃)) A .maximal) :
    Execution.SameCounts
      (staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal)) A .maximal
      (staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A .maximal)) A .maximal :=
  sameCounts_bracketings_of_finiteClasses (.of_keepsEachPartner hsepR hinR hinstR)
    (.of_keepsEachPartner hsepL hinL hinstL) hU

/-- **Item F30 restated, on sets.** With every stage on the same symbols `A`: if each literal of
the union with a symbol of `A` has at most one partner, the first part of each bracketing is
normalising (every clause in some class), and (Inst) holds for both bracketings, the staged
executions of the two bracketings have the same resolvents. -/
theorem sameResolvents_bracketings_of_atMostOnePartner
    (h : AtMostOnePartner (direct Φ₁ (Sum.elim Φ₂ Φ₃)) A)
    (hnormR : EveryClauseInClass (Sum.elim Φ₂ Φ₃) A)
    (hinstR :
      KeepsEachPartner Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal) A)
    (hnormL : EveryClauseInClass (Sum.elim Φ₁ Φ₂) A)
    (hinstL :
      KeepsEachPartner Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A .maximal) A) :
    Execution.SameResolvents
      (staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal)) A .maximal
      (staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A .maximal)) A .maximal :=
  sameResolvents_bracketings (.of_atMostOnePartner h hnormR hinstR)
    (.of_atMostOnePartner h.bracketing hnormL hinstL)

/-- **Item F30 restated, on counts.** Under the hypotheses of
`sameResolvents_bracketings_of_atMostOnePartner`, when the union has finitely many classes, the
staged executions of the two bracketings have the same counts. -/
theorem sameCounts_bracketings_of_atMostOnePartner
    (h : AtMostOnePartner (direct Φ₁ (Sum.elim Φ₂ Φ₃)) A)
    (hnormR : EveryClauseInClass (Sum.elim Φ₂ Φ₃) A)
    (hinstR :
      KeepsEachPartner Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal) A)
    (hnormL : EveryClauseInClass (Sum.elim Φ₁ Φ₂) A)
    (hinstL :
      KeepsEachPartner Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A .maximal) A)
    (hU : Execution.FiniteClasses (direct Φ₁ (Sum.elim Φ₂ Φ₃)) A .maximal) :
    Execution.SameCounts
      (staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal)) A .maximal
      (staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A .maximal)) A .maximal :=
  sameCounts_bracketings_of_finiteClasses (.of_atMostOnePartner h hnormR hinstR)
    (.of_atMostOnePartner h.bracketing hnormL hinstL) hU

end Maximal

/-! #### Closure -/

section Closed

variable {A A' C : Symbol → Prop}

/-- **Associativity under closure, on sets.** If the symbols executed first in each bracketing are
second-stage symbols and private to its rest, the staged executions of the two bracketings have
the same resolvents. No other condition is needed. -/
theorem sameResolvents_bracketings_closed (hAC : ∀ x, A x → C x) (hA'C : ∀ x, A' x → C x)
    (hR : Private Φ₁ A) (hL : Private Φ₃ A') :
    Execution.SameResolvents
      (staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .closed)) C .closed
      (staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A' .closed)) C .closed :=
  sameResolvents_bracketings_of_faithful (sameResolvents_closed hAC hR)
    (sameResolvents_closed hA'C hL)

/-- **Associativity under closure, on counts, when the union has finitely many classes.** -/
theorem sameCounts_bracketings_closed_of_finiteClasses (hAC : ∀ x, A x → C x)
    (hA'C : ∀ x, A' x → C x) (hR : Private Φ₁ A) (hL : Private Φ₃ A')
    (hU : Execution.FiniteClasses (direct Φ₁ (Sum.elim Φ₂ Φ₃)) C .closed) :
    Execution.SameCounts
      (staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .closed)) C .closed
      (staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A' .closed)) C .closed :=
  sameCounts_bracketings_of_faithful (sameCounts_closed_of_finiteClasses hAC hR (Or.inr hU))
    (sameCounts_closed_of_finiteClasses hA'C hL
      (Or.inr ((sameCounts_unions Φ₁ Φ₂ Φ₃ C .closed).finiteClasses_iff.1 hU)))

end Closed

end Triples

end Staging

end TranscendentalSyntax
