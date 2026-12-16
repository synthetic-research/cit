import TranscendentalSyntax.Examples.Staging.Competition
import TranscendentalSyntax.Execution.Agreement
import TranscendentalSyntax.Staging.Conditions

/-!
# Competition under closure

The competition examples of `Examples/Staging/Competition.lean`, computed there under structural
maximality on all symbols, hold under closure as well. Both stages select the symbol `c` alone
(`Examples.onlyC`): in the notation of `Staging/Counting.lean`, where the first stage selects
`A` and the second `C ⊇ A`, here `A = C = {c}`.

* **The same executions.** Every literal of these programmes is on `c` and complementary to a
  literal of its programme (`Examples.OnC`, checked by `decide` through `Examples.onC_of_list`).
  Closure on `c` then accepts the same interactions as structural maximality on all symbols
  (`Examples.maximal_iff_closed`): closure and structural maximality agree when every literal has
  a partner (`EveryLiteralHasPartner.accepted_iff`, `Execution/Agreement.lean`), and selecting `c`
  alone agrees with selecting every symbol when every literal is on `c`
  (`Interaction.accepted_iff_of_symbols`). So the listed classes and the resolvents of
  `Examples/Staging/Competition.lean` carry over (`Execution.Listing.change`,
  `Execution.ResolventsAre.change`).
* **On counts** (the right bracketing of `𝒜' = ([−c] + [+c], [+c] + [−c], ∅)`). The union has four
  classes and the staged programme two, all with resolvent `[]`, so the direct and the staged
  execution have the same resolvents and not the same counts
  (`Competition.OnCounts.closed_sameResolvents`, `Competition.OnCounts.closed_not_sameCounts`). The
  left bracketing has four classes and the right one two
  (`Competition.OnCounts.closed_bracketings_differ`).
* **On sets** (`Ψ = [+c, d] + [−c]`, `Ψ' = [−c, a] + [+c]`). The staged execution has the
  resolvents `[d]` and `[a]`, the direct one `[]`, `[d]`, `[a]` and `[d, a]`, so they do not have
  the same resolvents (`Competition.OnSets.closed_not_sameResolvents`).
* **Why closure does not help.** Under closure, staging keeps the resolvents when no literal of the
  second programme `Ψ'` has a symbol selected in the first stage: that is the hypothesis
  `Staging.Private Ψ' A` of `Staging.sameResolvents_closed` (`Staging/Counting.lean`). Here
  `c` is not private: `Ψ'` has literals on `c` (`Competition.OnCounts.not_private`,
  `Competition.OnSets.not_private`), and they compete with those of `Ψ` for the same partners. The
  examples show what fails without privacy: on sets the resolvents differ, and on counts the
  number of classes differs although the resolvents agree.

Sources. The paper's Example 3.4 (`ex:competition`), items (1) and (2), with the triple `𝒜'` of
item F10, as in `Examples/Staging/Competition.lean`, where the paper's saturation is structural
maximality. The design note, `docs/reconstruction.md`, §4.2, item 1: "Competition, where each
occurrence is used once, belongs to interaction itself and remains under closure."
-/

namespace TranscendentalSyntax

universe u

namespace Examples

open Interaction Execution

/-- The symbol `c` alone. -/
def onlyC : Sym → Prop :=
  fun s => s = .c

/-- Every literal of the programme is on `c` and complementary to a literal of the programme. -/
def OnC {ι : Type u} (P : ι → Clause Sym) : Prop :=
  ∀ i (k : Nat) (a : Literal Sym), (P i)[k]? = some (Item.literal a) →
    a.symbol = .c ∧ HasPartner P a

/-- **Closure on `c` and structural maximality on all symbols** accept the same interactions of a
programme whose literals are all on `c` and have partners. -/
theorem maximal_iff_closed {ι : Type u} {P : ι → Clause Sym} (h : OnC P) (δ : Interaction ι) :
    δ.Accepted P all .maximal ↔ δ.Accepted P onlyC .closed :=
  (accepted_iff_of_symbols (fun i k a hk => ⟨fun _ => (h i k a hk).1, fun _ => trivial⟩)
    .maximal δ).trans
    (EveryLiteralHasPartner.accepted_iff (fun i k a hk _ => (h i k a hk).2) δ).symm

/-- A programme is `OnC` when every literal of the clauses at a list of indices that names every
index is on `c` and has the other sign, the same symbol and the same argument as a literal of one
of these clauses. The condition can be checked by `decide`. -/
theorem onC_of_list {ι : Type u} {P : ι → Clause Sym} (is : List ι) (his : ∀ i, i ∈ is)
    (h : ∀ i ∈ is, ∀ a ∈ (P i).filterMap Item.literal?, a.symbol = .c ∧
      ∃ j ∈ is, ∃ b ∈ (P j).filterMap Item.literal?,
        a.sign ≠ b.sign ∧ a.symbol = b.symbol ∧ a.arg = b.arg) :
    OnC P := by
  intro i k a hk
  obtain ⟨hc, j, -, b, hb, hs, hsym, harg⟩ :=
    h i (his i) a (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hk, rfl⟩)
  obtain ⟨x, hx, hxb⟩ := List.mem_filterMap.1 hb
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hx
  cases x with
  | term t => simp at hxb
  | literal b' =>
    simp only [Item.literal?_literal, Option.some.injEq] at hxb
    subst hxb
    exact ⟨hc, j, m, b', hm, hs, hsym, Term.var, Term.var, by rw [harg]⟩

namespace Competition

/-! ### On counts -/

namespace OnCounts

theorem pair_onC : OnC Pair.P :=
  onC_of_list [.x, .y] (fun i => by cases i <;> decide) (by decide)

theorem union_onC : OnC Union.P :=
  onC_of_list [.n₁, .p₁, .p₂, .n₂] (fun i => by cases i <;> decide) (by decide)

theorem staged_onC : OnC Staged.Q :=
  onC_of_list [.inl .x, .inl .y, .inr ()]
    (fun i => by
      rcases i with i | u
      · cases i <;> decide
      · cases u
        decide)
    (by decide)

theorem leftStaged_onC : OnC LeftStaged.Q :=
  onC_of_list [.inr .p₁n₁, .inr .p₁n₂, .inr .p₂n₁, .inr .p₂n₂]
    (fun i => by
      rcases i with e | k
      · exact e.elim
      · cases k <;> decide)
    (by decide)

/-- `c` is not private to the first stage: the second programme `[−c] + [+c]` has literals on
`c`. -/
theorem not_private : ¬ Staging.Private Pair.P onlyC :=
  fun h => h .x 0 (lit .pos .c) rfl rfl

/-- The direct programme of the right bracketing of `𝒜'` is the union, under closure on `c`. -/
def directClosed : Correspondence (Staging.direct Pair.P Pair.P) Union.P onlyC .closed :=
  Correspondence.reindex
    (fun | .inl .x => .p₁ | .inl .y => .n₁ | .inr .x => .p₂ | .inr .y => .n₂)
    (fun | .p₁ => .inl .x | .n₁ => .inl .y | .p₂ => .inr .x | .n₂ => .inr .y)
    (fun i => by rcases i with i | i <;> cases i <;> rfl)
    (fun i => by cases i <;> rfl)
    (fun i => by rcases i with i | i <;> cases i <;> rfl)
    onlyC .closed

/-- The staged programme of the right bracketing, under closure on `c` in both stages, corresponds
to `[−c] + [+c] + []`. -/
noncomputable def stagedClosed :
    Correspondence (Staging.staged Pair.P Pair.P (rep Pair.P onlyC .closed)) Staged.Q onlyC
      .closed :=
  (Pair.listing.change (maximal_iff_closed pair_onC)).stagedCorrespondence Pair.P (fun _ => [])
    (fun _ => by
      show Clause.Variant ((pair Pair.Idx.x Pair.Idx.y 0 0).resolvent Pair.P) []
      rw [Pair.resolvent]
      exact Clause.Variant.refl _)
    onlyC .closed

/-- The staged programme of the left bracketing, under closure on `c`, corresponds to four empty
clauses. -/
noncomputable def leftStagedClosed :
    Correspondence (Staging.staged Empty.elim Union.P (rep Union.P onlyC .closed)) LeftStaged.Q
      onlyC .closed :=
  (Union.listing.change (maximal_iff_closed union_onC)).stagedCorrespondence Empty.elim
    (fun _ => [])
    (fun k => by
      show Clause.Variant ((Union.classes k).resolvent Union.P) []
      rw [Union.resolvent]
      exact Clause.Variant.refl _)
    onlyC .closed

/-- **The same resolvents under closure**: both executions have the resolvents `{[]}`. -/
theorem closed_sameResolvents :
    SameResolvents (Staging.direct Pair.P Pair.P) onlyC .closed
      (Staging.staged Pair.P Pair.P (rep Pair.P onlyC .closed)) onlyC .closed :=
  ResolventsAre.sameResolvents
    (directClosed.resolventsAre (Union.resolventsAre.change (maximal_iff_closed union_onC)))
    (stagedClosed.resolventsAre (Staged.resolventsAre.change (maximal_iff_closed staged_onC)))

/-- **Not the same counts under closure**: four classes against two. -/
theorem closed_not_sameCounts :
    ¬ SameCounts (Staging.direct Pair.P Pair.P) onlyC .closed
      (Staging.staged Pair.P Pair.P (rep Pair.P onlyC .closed)) onlyC .closed :=
  ((Union.listing.change (maximal_iff_closed union_onC)).transfer directClosed).not_sameCounts
    ((Staged.listing.change (maximal_iff_closed staged_onC)).transfer stagedClosed) fun g =>
      not_injective_of_three g (a₁ := .p₁n₁) (a₂ := .p₁n₂) (a₃ := .p₂n₁) (by decide) (by decide)
        (by decide) fun x y z => by cases x <;> cases y <;> cases z <;> simp

/-- **Associativity fails under closure**: the left bracketing of `𝒜'` has four classes and the
right one two. -/
theorem closed_bracketings_differ :
    ¬ SameCounts (Staging.staged Empty.elim Union.P (rep Union.P onlyC .closed)) onlyC .closed
      (Staging.staged Pair.P Pair.P (rep Pair.P onlyC .closed)) onlyC .closed :=
  ((LeftStaged.listing.change (maximal_iff_closed leftStaged_onC)).transfer
      leftStagedClosed).not_sameCounts
    ((Staged.listing.change (maximal_iff_closed staged_onC)).transfer stagedClosed) fun g =>
      not_injective_of_three g (a₁ := .inr .p₁n₁) (a₂ := .inr .p₁n₂) (a₃ := .inr .p₂n₁)
        (by simp) (by simp) (by simp) fun x y z => by cases x <;> cases y <;> cases z <;> simp

end OnCounts

/-! ### On sets -/

namespace OnSets

theorem first_onC : OnC First.P :=
  onC_of_list [.pd, .n] (fun i => by cases i <;> decide) (by decide)

theorem union_onC : OnC Union.P :=
  onC_of_list [.pd, .n, .na, .p] (fun i => by cases i <;> decide) (by decide)

theorem staged_onC : OnC Staged.Q :=
  onC_of_list [.inl .na, .inl .p, .inr ()]
    (fun i => by
      rcases i with i | u
      · cases i <;> decide
      · cases u
        decide)
    (by decide)

/-- `c` is not private to the first stage: the second programme `[−c, a] + [+c]` has literals on
`c`. -/
theorem not_private : ¬ Staging.Private Staged.P' onlyC :=
  fun h => h .p 0 (lit .pos .c) rfl rfl

/-- The direct programme is the union, under closure on `c`. -/
def directClosed : Correspondence (Staging.direct Staged.P' First.P) Union.P onlyC .closed :=
  Correspondence.reindex
    (fun | .inl .na => .na | .inl .p => .p | .inr .pd => .pd | .inr .n => .n)
    (fun | .na => .inl .na | .p => .inl .p | .pd => .inr .pd | .n => .inr .n)
    (fun i => by rcases i with i | i <;> cases i <;> rfl)
    (fun i => by cases i <;> rfl)
    (fun i => by rcases i with i | i <;> cases i <;> rfl)
    onlyC .closed

/-- The staged programme, under closure on `c` in both stages, corresponds to
`[−c, a] + [+c] + [d]`. -/
noncomputable def stagedClosed :
    Correspondence (Staging.staged Staged.P' First.P (rep First.P onlyC .closed)) Staged.Q onlyC
      .closed :=
  (First.listing.change (maximal_iff_closed first_onC)).stagedCorrespondence Staged.P'
    (fun _ => [const .d])
    (fun _ => by
      show Clause.Variant ((pair First.Idx.pd First.Idx.n 0 0).resolvent First.P) [const .d]
      rw [First.resolvent]
      exact Clause.Variant.refl _)
    onlyC .closed

/-- **Not the same resolvents under closure.** This negates the conclusion of
`Staging.sameResolvents_closed` for `A = C = {c}`, whose other hypothesis, `A ⊆ C`, holds; `c` is
not private (`not_private`). The direct execution has the resolvent `[]`, and no class of the staged
execution has a variant of it. -/
theorem closed_not_sameResolvents :
    ¬ SameResolvents (Staging.staged Staged.P' First.P (rep First.P onlyC .closed)) onlyC .closed
      (Staging.direct Staged.P' First.P) onlyC .closed := by
  intro h
  obtain ⟨-, h⟩ := sameResolvents_iff.1 (h.trans directClosed.sameResolvents)
  obtain ⟨δ, hδ, hv⟩ := h _ ((Union.listing.change (maximal_iff_closed union_onC)).accepted .pn)
  obtain ⟨r, hr, hv'⟩ := (stagedClosed.resolventsAre
    (Staged.resolventsAre.change (maximal_iff_closed staged_onC))).1 δ hδ
  have h₀ : Clause.Variant [] ((Union.classes .pn).resolvent Union.P) := by
    rw [Union.resolvent]
    exact Clause.Variant.refl _
  have hlen := (h₀.trans (hv.trans hv')).length_eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp at hlen

end OnSets

end Competition

end Examples

end TranscendentalSyntax
