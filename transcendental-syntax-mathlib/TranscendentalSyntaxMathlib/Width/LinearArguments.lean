import TranscendentalSyntaxMathlib.Width.ReachedSites
import TranscendentalSyntaxMathlib.Width.ShiftGradedClauses

/-!
# Rows 2 and 4: unary symbols and linear arguments

Rows 2 ("unary symbols") and 4 ("linear") of Table 5 of Theorem 7.12, "Decidable fragments"
(RES-082), of Paper IV (Resources) at main 67ceca11, Section 7.7, with their proofs in Appendix
A.6 ("Linear arguments and one-sided sharing"). Both rows are conditions on the arguments on `R`.

* **Row 4** (`LinearArguments`): every argument on `R` is linear, the core's
  `ResourceOverlay.Linear`. This is the paper's "no variable occurs in it twice" (Section 2): a
  term is linear exactly when each variable has at most one place in it
  (`linear_iff_eq_of_subtermAt_var`, with `Linear.eq_of_subtermAt_var` and
  `exists_subtermAt_var_of_not_absent`). A transition from a position with a linear argument is
  no internal switch (`Transition.not_internalSwitch_of_linear`), so in row 4 the address automaton
  has none (`LinearArguments.noInternalSwitch`), and (H) holds exactly when `H_{2|P|}` does
  (`linearArguments_satisfiesH_iff`), by `satisfiesHeight_of_noInternalSwitch`. Linear arguments
  are needed only at the positions with a partner on `R` (`Width/PartnerSetPumping.lean`).
* **Row 2** (`UnaryChain`, `UnarySymbols`): every argument on `R` is ground or
  `a₁(a₂(⋯ aₙ(y)))`, for symbols `aᵢ` and `n ≥ 0`, where `a(t)` is the pair `(a, t)` (Paper IV,
  Section 2, "Terms"). Such an argument is linear (`UnaryChain.linear`,
  `linear_of_forall_absent`), so row 2 lies in row 4 (`UnarySymbols.linearArguments`) and takes
  its bound (`unarySymbols_satisfiesH_iff`), as the caption of Table 5 says.

The converse, `H_d` implies (H), holds for every `d` (`SatisfiesHeight.satisfiesH`). The symbol `c`
of the two theorems plays the paper's `nil`, as in rows 1 and 14. The costs of the rows, the
decisions by pushdown reachability, are not formalised.

Uses, from the core: `ResourceOverlay.Linear`, `ResourceOverlay.Disjoint`, `Term.Absent`, `Item`,
`Literal`. From this package: `Width/ReachedSites.lean` (`satisfiesHeight_of_noInternalSwitch`),
`Width/AddressAutomaton.lean` (`Situation` with `state`, `State` with `index` and `pos`,
`Transition`, `IsInternalSwitch`, `subtermAt_pair_append`, `eq_nil_of_subtermAt_eq_some`),
`Width/Rounds.lean` (`subtermAt`, `subtermAt_cons_eq_some`), `Width/RouteFlows.lean`
(`literalAt`), `Width/ShiftGradedClauses.lean` (`mem_of_literalAt`), `Width/CycleRankOne.lean`
(`argAt_of_literalAt`, `sizeOnR`) and `Width/Matchings.lean` (`SatisfiesH`, `SatisfiesHeight`,
`SatisfiesHeight.satisfiesH`). From Mathlib: `List.eq_nil_or_concat'`, `List.append_cancel_right`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Linear terms -/

section Linear

/-- **A variable of a subterm occurs in the term**: if `y` is not absent from the subterm of `t` at
an address, it is not absent from `t`. -/
theorem not_absent_of_subtermAt {t : Term Symbol} {y : Nat} :
    ∀ {ω : Address} {u : Term Symbol}, subtermAt t ω = some u → ¬ Term.Absent y u →
      ¬ Term.Absent y t
  | [], u, h, hu => by
    have he : t = u := Option.some.inj h
    subst he
    exact hu
  | b :: _, _, h, hu => by
    obtain ⟨l, r, hω, rfl⟩ := subtermAt_cons_eq_some.mp h
    refine not_absent_of_subtermAt hω fun hlr => hu ?_
    have hlr' : Term.Absent y l ∧ Term.Absent y r := hlr
    cases b
    · exact hlr'.1
    · exact hlr'.2

/-- **A variable has at most one place in a linear term**: two addresses at which a linear term
has the same variable are equal. -/
theorem Linear.eq_of_subtermAt_var {y : Nat} :
    ∀ {t : Term Symbol} {ω ω' : Address}, ResourceOverlay.Linear t →
      subtermAt t ω = some (.var y) → subtermAt t ω' = some (.var y) → ω = ω'
  | .var _, _, _, _, h, h' => by
    rw [eq_nil_of_subtermAt_eq_some rfl h, eq_nil_of_subtermAt_eq_some rfl h']
  | .symbol _, ω, _, _, h, _ => by
    have hω : ω = [] := eq_nil_of_subtermAt_eq_some rfl h
    subst hω
    exact nomatch Option.some.inj h
  | .pair l r, ω, ω', hlin, h, h' => by
    obtain ⟨hl, hr, hd⟩ := hlin
    have hy : ¬ Term.Absent y (Term.var y : Term Symbol) := fun hy => hy rfl
    rcases List.eq_nil_or_concat' ω with rfl | ⟨α, b, rfl⟩
    · exact nomatch Option.some.inj h
    rcases List.eq_nil_or_concat' ω' with rfl | ⟨α', b', rfl⟩
    · exact nomatch Option.some.inj h'
    rw [subtermAt_pair_append] at h h'
    cases b <;> cases b'
    · change subtermAt l α = _ at h
      change subtermAt l α' = _ at h'
      rw [Linear.eq_of_subtermAt_var hl h h']
    · change subtermAt l α = _ at h
      change subtermAt r α' = _ at h'
      exact absurd (hd y (not_absent_of_subtermAt h hy)) (not_absent_of_subtermAt h' hy)
    · change subtermAt r α = _ at h
      change subtermAt l α' = _ at h'
      exact absurd (hd y (not_absent_of_subtermAt h' hy)) (not_absent_of_subtermAt h hy)
    · change subtermAt r α = _ at h
      change subtermAt r α' = _ at h'
      rw [Linear.eq_of_subtermAt_var hr h h']

/-- **A variable occurs at a place**: a variable that is not absent from `t` is the subterm of `t`
at some address. -/
theorem exists_subtermAt_var_of_not_absent {y : Nat} :
    ∀ {t : Term Symbol}, ¬ Term.Absent y t → ∃ ω, subtermAt t ω = some (.var y)
  | .var x, h => by
    have hx : x = y := by
      by_contra hne
      exact h hne
    subst hx
    exact ⟨[], rfl⟩
  | .symbol _, h => absurd trivial h
  | .pair l r, h => by
    by_cases hl : Term.Absent y l
    · have hr : ¬ Term.Absent y r := fun hr => h ⟨hl, hr⟩
      obtain ⟨ω, hω⟩ := exists_subtermAt_var_of_not_absent hr
      exact ⟨ω ++ [true], by rw [subtermAt_pair_append]; exact hω⟩
    · obtain ⟨ω, hω⟩ := exists_subtermAt_var_of_not_absent hl
      exact ⟨ω ++ [false], by rw [subtermAt_pair_append]; exact hω⟩

/-- **Linear terms are those in which no variable occurs twice** (Paper IV, Section 2): the core's
`ResourceOverlay.Linear` holds exactly when each variable has at most one place. -/
theorem linear_iff_eq_of_subtermAt_var {t : Term Symbol} :
    ResourceOverlay.Linear t ↔ ∀ y ω ω', subtermAt t ω = some (.var y) →
      subtermAt t ω' = some (.var y) → ω = ω' := by
  refine ⟨fun h y _ _ => Linear.eq_of_subtermAt_var h, fun h => ?_⟩
  induction t with
  | var => trivial
  | symbol => trivial
  | pair l r ihl ihr =>
    have hchild : ∀ (b : Bool) y ω ω', subtermAt (if b then r else l) ω = some (.var y) →
        subtermAt (if b then r else l) ω' = some (.var y) → ω = ω' := by
      intro b y ω ω' hω hω'
      rw [← subtermAt_pair_append] at hω hω'
      exact List.append_cancel_right (h y _ _ hω hω')
    refine ⟨ihl fun y ω ω' => hchild false y ω ω', ihr fun y ω ω' => hchild true y ω ω',
      fun y hy => ?_⟩
    by_contra hr
    obtain ⟨ω, hω⟩ := exists_subtermAt_var_of_not_absent hy
    obtain ⟨ω', hω'⟩ := exists_subtermAt_var_of_not_absent hr
    have he := h y (ω ++ [false]) (ω' ++ [true]) (by rw [subtermAt_pair_append]; exact hω)
      (by rw [subtermAt_pair_append]; exact hω')
    simpa using congrArg List.getLast? he

/-- **A ground term is linear**: no variable occurs in it at all. -/
theorem linear_of_forall_absent : ∀ {t : Term Symbol}, (∀ y, Term.Absent y t) →
    ResourceOverlay.Linear t
  | .var _, _ => trivial
  | .symbol _, _ => trivial
  | .pair l r, h => by
    have h' : ∀ y, Term.Absent y l ∧ Term.Absent y r := h
    exact ⟨linear_of_forall_absent fun y => (h' y).1, linear_of_forall_absent fun y => (h' y).2,
      fun y hy => absurd (h' y).1 hy⟩

end Linear

/-! ## The rows -/

section Rows

/-- **Row 4 of Table 5** ("linear", Theorem 7.12, RES-082): every argument on `R` is linear, the
core's `ResourceOverlay.Linear`: no variable occurs in it twice. -/
def LinearArguments (P : ι → Clause Symbol) (R : Symbol → Prop) : Prop :=
  ∀ (i : ι) (a : Literal Symbol), Item.literal a ∈ P i → R a.symbol → ResourceOverlay.Linear a.arg

/-- **A unary chain** `a₁(a₂(⋯ aₙ(y)))`, for symbols `aᵢ` and `n ≥ 0`, where `a(t)` is the pair
`(a, t)`: a variable, or the pair of a symbol and a unary chain. -/
inductive UnaryChain : Term Symbol → Prop
  /-- A variable, `n = 0`. -/
  | var (y : Nat) : UnaryChain (.var y)
  /-- The pair `a(t) = (a, t)` of a symbol and a unary chain. -/
  | cons (a : Symbol) {t : Term Symbol} : UnaryChain t → UnaryChain (.pair (.symbol a) t)

/-- **Row 2 of Table 5** ("unary symbols", Theorem 7.12, RES-082): every argument on `R` is ground
or a unary chain `a₁(a₂(⋯ aₙ(y)))`. -/
def UnarySymbols (P : ι → Clause Symbol) (R : Symbol → Prop) : Prop :=
  ∀ (i : ι) (a : Literal Symbol), Item.literal a ∈ P i → R a.symbol →
    (∀ y, Term.Absent y a.arg) ∨ UnaryChain a.arg

/-- **A unary chain is linear**: its one variable occurs once. -/
theorem UnaryChain.linear {t : Term Symbol} (h : UnaryChain t) : ResourceOverlay.Linear t := by
  induction h with
  | var => trivial
  | cons _ _ ih => exact ⟨trivial, ih, fun _ hx => absurd trivial hx⟩

/-- **Row 2 lies in row 4** (the caption of Table 5): a ground argument and a unary chain are
linear. -/
theorem UnarySymbols.linearArguments {P : ι → Clause Symbol} {R : Symbol → Prop}
    (h : UnarySymbols P R) : LinearArguments P R := fun i a ha hR =>
  (h i a ha hR).elim linear_of_forall_absent UnaryChain.linear

/-- **A transition from a position with a linear argument is no internal switch**: an internal
switch joins two places of one variable in the argument at its position, which a linear argument
does not have. -/
theorem AddressAutomaton.Transition.not_internalSwitch_of_linear {P : ι → Clause Symbol}
    {R : Symbol → Prop} {x y : AddressAutomaton.Situation ι}
    (h : AddressAutomaton.Transition P R x y)
    (hlin : ∀ a, literalAt P x.state.index x.state.pos = some a → R a.symbol →
      ResourceOverlay.Linear a.arg) :
    ¬ AddressAutomaton.IsInternalSwitch x y := by
  intro hi
  cases h with
  | descent => exact nomatch hi.2.1
  | ascent => exact nomatch hi.1
  | crossing => exact nomatch hi.1
  | @switch _ p p' _ _ _ _ hp _ hne hz hz' =>
    have hpp : p' = p := hi.2.2.2
    subst hpp
    obtain ⟨a, ha, hR⟩ := hp
    rw [argAt_of_literalAt ha] at hz hz'
    exact hne (by rw [Linear.eq_of_subtermAt_var (hlin a ha hR) hz hz'])

/-- **No internal switch in row 4** (Appendix A.6, before the proof of row 4): an internal switch
joins two places of one variable in one argument, which a linear argument does not have. -/
theorem LinearArguments.noInternalSwitch {P : ι → Clause Symbol} {R : Symbol → Prop}
    (hP : LinearArguments P R) :
    ∀ x y, AddressAutomaton.Transition P R x y → ¬ AddressAutomaton.IsInternalSwitch x y :=
  fun _ _ h => h.not_internalSwitch_of_linear fun a ha hR => hP _ a (mem_of_literalAt ha) hR

/-- **Row 4 of Theorem 7.12** (RES-082; the proof of row 4 in Appendix A.6): a finite programme
whose arguments on `R` are all linear satisfies (H) on `R` exactly when it satisfies `H_{2|P|}`.
The symbol `c` plays the paper's `nil`. -/
theorem linearArguments_satisfiesH_iff [Fintype ι] {P : ι → Clause Symbol} {R : Symbol → Prop}
    (c : Symbol) (hP : LinearArguments P R) :
    SatisfiesH P R ↔ SatisfiesHeight P R (2 * sizeOnR P R) :=
  ⟨AddressAutomaton.satisfiesHeight_of_noInternalSwitch c hP.noInternalSwitch,
    SatisfiesHeight.satisfiesH⟩

/-- **Row 2 of Theorem 7.12** (RES-082; Appendix A.6, after the proof of row 4): a finite
programme whose arguments on `R` are all ground or unary chains `a₁(a₂(⋯ aₙ(y)))` satisfies (H) on
`R` exactly when it satisfies `H_{2|P|}`. The symbol `c` plays the paper's `nil`. -/
theorem unarySymbols_satisfiesH_iff [Fintype ι] {P : ι → Clause Symbol} {R : Symbol → Prop}
    (c : Symbol) (hP : UnarySymbols P R) :
    SatisfiesH P R ↔ SatisfiesHeight P R (2 * sizeOnR P R) :=
  linearArguments_satisfiesH_iff c hP.linearArguments

end Rows

end Matchings
end Contraction
