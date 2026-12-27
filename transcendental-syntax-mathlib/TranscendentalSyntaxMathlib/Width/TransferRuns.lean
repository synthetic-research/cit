import TranscendentalSyntaxMathlib.Width.AddressPumping
import TranscendentalSyntaxMathlib.Width.Transfers

/-!
# Transfers along routes, and their bounds

The routes of the proofs of rows 9 and 12 of Table 5 of Theorem 7.12, "Decidable fragments"
(RES-082), of Paper IV (Resources), Section 7.7, with their composite transfers, and the part
*Bounded transfers* of the proof of row 9 (Appendix A.6, "Rows 9 and 12: transfers"): under (H),
the leaves of the composite transfers have addresses shorter than `2|P|` and symbols of `P`.

**Stacks.** Addresses are read from the place up to the root, as in `Width/Rounds.lean`, and a
stack lists the letters still to descend, from the root down: the stack that holds the address
`ω` is `ω.reverse`, which spells the paper's address `ω` from the root.

* **Runs without internal switches** (`AddressAutomaton.Leads`): finitely many transitions of the
  address automaton of Definition 7.6, none of them an internal switch. Such a run
  * keeps being one when an address is put below all its stacks (`Leads.pushBottom`);
  * read backwards, with `↓` and `↑` exchanged, is again one (`Leads.flipDir`): a descent becomes
    an ascent, a crossing a crossing and a switch a switch;
  * descends from the root of a position to an address of its argument (`leads_descend_root`),
    ascends back (`leads_ascend_root`), switches between two places of one variable at two
    positions of one index (`leads_switch`), crosses between partners (`leads_crossing`), and
    turns: descends from the root to a place of a variable, switches to a place of it at another
    position of the index, and ascends to the root there (`leads_turn`);
  * is a run of the automaton (`Leads.exists_run`), so that, from an empty stack, its stacks stay
    shorter than `2|P|` under (H), by Lemma 7.7(3) (`Leads.length_stack_lt`).
* **The routes** (`ReachedTransfer`): from an occurrence `o₀` of a matching, a route alternates
  links and turns between two positions on `R` of one instance; along it the transfer of each turn
  (`turnTransfer`) is composed after the transfer so far (`Transfer.andThen`). The occurrences
  reached lie on `R` (`ReachedTransfer.positionOn`).
* **Transfers compute values** (`ReachedTransfer.apply_eq`): under a unifier `θ` of the matching,
  the transfer reached at `o` maps the value of the argument at `o₀` to the value of the argument
  at `o`. Along a link the two values agree; along a turn the transfer of the turn computes the
  next argument, as composition never meets a variable.
* **Each leaf is read by runs** (`LeafPaths`, `ReachedTransfer.leafPaths`), the paper's run of an
  entry: a symbol leaf `c` at the address `ω` by a run from the place of `c`, with the empty stack,
  to the root of the occurrence, with the stack `ω.reverse`; an address leaf `α` at `ω` by a run
  from the root of `o₀`, with the stack `α.reverse`, that reaches the empty stack and goes on to
  the root of the occurrence, with the stack `ω.reverse`. A link adds a crossing. A turn writes
  the symbols of the next argument, each read by an ascent from its place, and reads each
  variable of the next argument at a place `ω₁` of it in the argument that the turn leaves. A
  leaf of the transfer so far at `ω₁` or below it gets a descent from the root to that place, an
  external switch and an ascent (`leads_turn`). When `ω₁` lies strictly below an address leaf of
  the transfer so far, the runs of that leaf, with the rest of `ω₁` put below their stacks
  (`Leads.pushBottom`), descend to the place of the variable, where the stack is empty, and go
  on by the switch and the ascent.
* **Bounded transfers** (`LeafBound`, `ReachedTransfer.leafBound`): under (H), every leaf of a
  transfer reached sits at an address shorter than `2|P|`; an address leaf reads an address
  shorter than `2|P|`, by the run read backwards; a symbol leaf writes a symbol of an argument on
  `R`; and no leaf is a variable.

The proof is the paper's, under a stronger hypothesis. The paper's part assumes only that the
matchings whose graphs are cycles are solvable; here (H), which implies that; rows 9 and 12 use
the bound only under (H). The paper reads a route as a sequence of positions; here it is the
derivation of `ReachedTransfer`, and the runs of the leaves are carried along it.

Two facts that the proofs of rows 9 and 12 need are proved in `Width/TransferFolding.lean`,
where the rows use them: that the composite transfer exists along a route of a solvable matching
when each turn leaves an argument that holds the variables of the next one
(`turnTransfer_ne_var`, `ReachedTransfer.exists_turn`), and that the transfers reached lie in a
finite list, in the role of the paper's `𝒯` (`transferList`, `ReachedTransfer.mem_transferList`).

Uses, from the core: `Interaction` with `Linked`, `argument`, `equations`, `literal`; `Occurrence`;
`Interaction.argument_eq_some`, `Interaction.solves_equations_iff`, `Literal.Complementary.symm`,
`Term.subst_rename`, `Solves`, `slot`. From Mathlib: `Relation.ReflTransGen`. From this package:
`Width/Transfers.lean` (`Transfer`, `Transfer.apply`, `Transfer.andThen`, `Transfer.atAddr_spec`,
`Transfer.andThen_leaf`, `Transfer.andThen_ne_var`, `Transfer.apply_andThen`, `turnTransfer`,
`apply_turnTransfer`, `turnTransfer_read`, `turnTransfer_sym`, `subtermAt_of_height_zero`),
`Width/AddressAutomaton.lean` (`Direction`, `State.AtPlace`, `Situation`, `Transition`, `IsRun`,
`IsInternalSwitch`, `NoInternalSwitch`, `argument_of_literalAt`, `subtermAt_append`),
`Width/AddressPumping.lean` (`IsRun.not_satisfiesH`), `Width/WalkMatchings.lean`
(`IsMatching.partners_of_linked`), `Width/Matchings.lean` (`IsMatching`, `SatisfiesH`),
`Width/RouteFlows.lean` (`literalAt`, `argAt`, `PositionOn`, `literal_eq_literalAt`,
`exists_of_literal_eq_some`), `Width/CycleRankOne.lean` (`sizeOnR`, `argAt_of_literalAt`) and
`Width/Rounds.lean` (`subtermAt`, `subtermAt_cons_eq_some`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork FiniteUnification

universe u v

variable {ι : Type u} {Symbol : Type v}

namespace AddressAutomaton

/-! ## Runs without internal switches -/

section Leads

variable (P : ι → Clause Symbol) (R : Symbol → Prop)

/-- **`x` leads to `y`**: finitely many transitions of the address automaton from `x` to `y`,
none of them an internal switch (Mathlib's `Relation.ReflTransGen`). -/
abbrev Leads (x y : Situation ι) : Prop :=
  Relation.ReflTransGen (fun a b => Transition P R a b ∧ ¬ IsInternalSwitch a b) x y

/-- **The situation `x` with the address `ζ` put below its stack.** -/
def pushBottom (ζ : Address) (x : Situation ι) : Situation ι :=
  ⟨x.state, x.stack ++ ζ⟩

/-- The other direction: `↑` for `↓`, and `↓` for `↑`. -/
def Direction.flip : Direction → Direction
  | .down => .up
  | .up => .down

/-- **The situation `x` with its direction exchanged.** -/
def flipDir (x : Situation ι) : Situation ι :=
  ⟨⟨x.state.index, x.state.pos, x.state.addr, x.state.dir.flip⟩, x.stack⟩

variable {P R}

/-- **A transition does not see what lies below the stack**: with an address put below both
stacks, it is still a transition. -/
theorem Transition.pushBottom {x y : Situation ι} (h : Transition P R x y) (ζ : Address) :
    Transition P R (pushBottom ζ x) (pushBottom ζ y) := by
  cases h with
  | @descent j p ω β b l r hp hω =>
    show Transition P R ⟨⟨j, p, ω, .down⟩, b :: (β ++ ζ)⟩ ⟨⟨j, p, b :: ω, .down⟩, β ++ ζ⟩
    exact .descent hp hω
  | @ascent j p ω β b h =>
    show Transition P R ⟨⟨j, p, b :: ω, .up⟩, β ++ ζ⟩ ⟨⟨j, p, ω, .up⟩, b :: (β ++ ζ)⟩
    exact .ascent h
  | crossing ha ha' hR hc => exact .crossing ha ha' hR hc
  | switch hp hp' hne hy hy' => exact .switch hp hp' hne hy hy'

/-- **Runs do not see what lies below the stack**: with an address put below all its stacks, a
run without internal switches is still one. -/
theorem Leads.pushBottom {x y : Situation ι} (h : Leads P R x y) (ζ : Address) :
    Leads P R (pushBottom ζ x) (pushBottom ζ y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih ⟨hs.1.pushBottom ζ, hs.2⟩

/-- **A transition read backwards**, with `↓` and `↑` exchanged, is a transition: a descent
becomes an ascent and an ascent a descent, a crossing between partners and a switch between two
places of one variable are crossed and switched the other way. -/
theorem Transition.flipDir {x y : Situation ι} (h : Transition P R x y) :
    Transition P R (flipDir y) (flipDir x) := by
  cases h with
  | @descent j p ω β b l r hp hω =>
    show Transition P R ⟨⟨j, p, b :: ω, .up⟩, β⟩ ⟨⟨j, p, ω, .up⟩, b :: β⟩
    exact .ascent ⟨hp, if b then r else l, by rw [subtermAt, hω]; rfl⟩
  | @ascent j p ω β b h =>
    show Transition P R ⟨⟨j, p, ω, .down⟩, b :: β⟩ ⟨⟨j, p, b :: ω, .down⟩, β⟩
    obtain ⟨hp, u, hu⟩ := h
    obtain ⟨l, r, hl, -⟩ := subtermAt_cons_eq_some.mp hu
    exact .descent hp hl
  | @crossing j j' p p' β a a' ha ha' hR hc =>
    show Transition P R ⟨⟨j', p', [], .up⟩, β⟩ ⟨⟨j, p, [], .down⟩, β⟩
    exact .crossing ha' ha (hc.2.1 ▸ hR) hc.symm
  | @switch j p p' ω ω' β y hp hp' hne hy hy' =>
    show Transition P R ⟨⟨j, p', ω', .down⟩, β⟩ ⟨⟨j, p, ω, .up⟩, β⟩
    exact .switch hp' hp (Ne.symm hne) hy' hy

/-- The other direction is `↓` exactly for `↑`. -/
theorem Direction.flip_eq_down {d : Direction} : d.flip = .down ↔ d = .up := by
  cases d <;> simp [Direction.flip]

/-- The other direction is `↑` exactly for `↓`. -/
theorem Direction.flip_eq_up {d : Direction} : d.flip = .up ↔ d = .down := by
  cases d <;> simp [Direction.flip]

/-- A transition read backwards is an internal switch exactly when it is one. -/
theorem isInternalSwitch_flipDir {x y : Situation ι} :
    IsInternalSwitch (flipDir y) (flipDir x) ↔ IsInternalSwitch x y := by
  simp only [IsInternalSwitch, flipDir, Direction.flip_eq_down, Direction.flip_eq_up]
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;> exact ⟨h₂, h₁, h₃.symm, h₄.symm⟩

/-- **A run read backwards**, with `↓` and `↑` exchanged, is again a run without internal
switches. -/
theorem Leads.flipDir {x y : Situation ι} (h : Leads P R x y) :
    Leads P R (flipDir y) (flipDir x) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    exact Relation.ReflTransGen.head
      ⟨hs.1.flipDir, fun hi => hs.2 (isInternalSwitch_flipDir.mp hi)⟩ ih

/-- **Descending** along the address `κ.reverse ++ α` of an argument on `R`, from its place `α`,
pops `κ` from the stack. -/
theorem leads_descend {j : ι} {p : Nat} (hp : PositionOn P R j p) {ξ : Address} :
    ∀ (κ α : Address) {u : Term Symbol}, subtermAt (argAt P j p) (κ.reverse ++ α) = some u →
      Leads P R ⟨⟨j, p, α, .down⟩, κ ++ ξ⟩ ⟨⟨j, p, κ.reverse ++ α, .down⟩, ξ⟩
  | [], α, _, _ => by simpa using Relation.ReflTransGen.refl
  | b :: κ, α, u, hu => by
    have hu' : subtermAt (argAt P j p) (κ.reverse ++ b :: α) = some u := by
      simpa [List.reverse_cons, List.append_assoc] using hu
    obtain ⟨v, hv⟩ : ∃ v, subtermAt (argAt P j p) (b :: α) = some v := by
      rw [subtermAt_append] at hu'
      obtain ⟨v, hv, -⟩ := Option.bind_eq_some_iff.mp hu'
      exact ⟨v, hv⟩
    obtain ⟨l, r, hα, -⟩ := subtermAt_cons_eq_some.mp hv
    have hstep : Leads P R ⟨⟨j, p, α, .down⟩, b :: (κ ++ ξ)⟩ ⟨⟨j, p, b :: α, .down⟩, κ ++ ξ⟩ :=
      Relation.ReflTransGen.single ⟨.descent hp hα, fun hi => nomatch hi.2.1⟩
    have h' := leads_descend (ξ := ξ) hp κ (b :: α) hu'
    simpa [List.reverse_cons, List.append_assoc] using Relation.ReflTransGen.trans hstep h'

/-- **Descending from the root** of an argument on `R` to its address `ω` pops `ω` from the
stack. -/
theorem leads_descend_root {j : ι} {p : Nat} (hp : PositionOn P R j p) {ω ξ : Address}
    {u : Term Symbol} (hu : subtermAt (argAt P j p) ω = some u) :
    Leads P R ⟨⟨j, p, [], .down⟩, ω.reverse ++ ξ⟩ ⟨⟨j, p, ω, .down⟩, ξ⟩ := by
  have h := leads_descend (ξ := ξ) hp ω.reverse [] (u := u) (by simpa using hu)
  simpa using h

/-- **Ascending** from the place `κ ++ α` of an argument on `R` to its place `α` pushes `κ` onto
the stack. -/
theorem leads_ascend {j : ι} {p : Nat} (hp : PositionOn P R j p) :
    ∀ (κ α ξ : Address), (∃ u, subtermAt (argAt P j p) (κ ++ α) = some u) →
      Leads P R ⟨⟨j, p, κ ++ α, .up⟩, ξ⟩ ⟨⟨j, p, α, .up⟩, κ.reverse ++ ξ⟩
  | [], α, ξ, _ => by simpa using Relation.ReflTransGen.refl
  | b :: κ, α, ξ, ⟨u, hu⟩ => by
    have hstep : Leads P R ⟨⟨j, p, b :: (κ ++ α), .up⟩, ξ⟩ ⟨⟨j, p, κ ++ α, .up⟩, b :: ξ⟩ :=
      Relation.ReflTransGen.single ⟨.ascent ⟨hp, u, hu⟩, fun hi => nomatch hi.1⟩
    obtain ⟨l, r, hl, -⟩ := subtermAt_cons_eq_some.mp hu
    have h' := leads_ascend hp κ α (b :: ξ) ⟨_, hl⟩
    simpa [List.reverse_cons, List.append_assoc] using Relation.ReflTransGen.trans hstep h'

/-- **Ascending to the root** of an argument on `R` from its address `ω` pushes `ω` onto the
stack. -/
theorem leads_ascend_root {j : ι} {p : Nat} (hp : PositionOn P R j p) {ω ξ : Address}
    {u : Term Symbol} (hu : subtermAt (argAt P j p) ω = some u) :
    Leads P R ⟨⟨j, p, ω, .up⟩, ξ⟩ ⟨⟨j, p, [], .up⟩, ω.reverse ++ ξ⟩ := by
  simpa using leads_ascend hp ω [] ξ ⟨u, by simpa using hu⟩

/-- **An external switch**, between two places of one variable at two different positions on `R`
of one index. -/
theorem leads_switch {j : ι} {p p' : Nat} {ω ω' : Address} {y : Nat} (hp : PositionOn P R j p)
    (hp' : PositionOn P R j p') (hne : p ≠ p') (hy : subtermAt (argAt P j p) ω = some (.var y))
    (hy' : subtermAt (argAt P j p') ω' = some (.var y)) (β : Address) :
    Leads P R ⟨⟨j, p, ω, .down⟩, β⟩ ⟨⟨j, p', ω', .up⟩, β⟩ :=
  Relation.ReflTransGen.single
    ⟨.switch hp hp' (fun h => hne (Prod.mk.inj h).1) hy hy', fun hi => hne hi.2.2.2.symm⟩

/-- **A crossing**, from the root of a position to the root of a partner. -/
theorem leads_crossing {j j' : ι} {p p' : Nat} {a a' : Literal Symbol}
    (ha : literalAt P j p = some a) (ha' : literalAt P j' p' = some a') (hR : R a.symbol)
    (hc : a.Complementary a') (β : Address) :
    Leads P R ⟨⟨j, p, [], .up⟩, β⟩ ⟨⟨j', p', [], .down⟩, β⟩ :=
  Relation.ReflTransGen.single ⟨.crossing ha ha' hR hc, fun hi => nomatch hi.1⟩

/-- **A turn**: from the root of a position `p` on `R`, descending to a place `ω₁` of a variable,
switching to a place `ω₂` of it at another position `p'` of the index, and ascending to the root
of `p'`, with the address `ζ` below. -/
theorem leads_turn {j : ι} {p p' : Nat} {ω₁ ω₂ : Address} {y : Nat} (hp : PositionOn P R j p)
    (hp' : PositionOn P R j p') (hne : p ≠ p')
    (hy : subtermAt (argAt P j p) ω₁ = some (.var y))
    (hy' : subtermAt (argAt P j p') ω₂ = some (.var y)) (ζ : Address) :
    Leads P R ⟨⟨j, p, [], .down⟩, (ζ ++ ω₁).reverse⟩ ⟨⟨j, p', [], .up⟩, (ζ ++ ω₂).reverse⟩ := by
  rw [List.reverse_append, List.reverse_append]
  exact Relation.ReflTransGen.trans (leads_descend_root hp hy)
    (Relation.ReflTransGen.trans (leads_switch hp hp' hne hy hy' _) (leads_ascend_root hp' hy'))

/-- **A run without internal switches is a run** of the automaton, from its first situation to
its last, when the first lies at a place. -/
theorem Leads.exists_run {x y : Situation ι} (h : Leads P R x y) (hx : x.state.AtPlace P R) :
    ∃ s n, IsRun P R s n ∧ NoInternalSwitch s n ∧ s 0 = x ∧ s n = y := by
  induction h with
  | refl =>
    exact ⟨fun _ => x, 0, ⟨hx, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
      fun i hi => absurd hi (Nat.not_lt_zero i), rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨s, n, hrun, hsw, h0, hn⟩ := ih
    refine ⟨fun i => if i ≤ n then s i else c, n + 1, ⟨?_, fun i hi => ?_⟩, fun i hi => ?_, ?_,
      ?_⟩
    · simpa using hrun.1
    · by_cases hin : i < n
      · simp only [show i ≤ n by omega, show i + 1 ≤ n by omega, ↓reduceIte]
        exact hrun.2 i hin
      · have hi' : i = n := by omega
        rw [hi']
        simp only [le_refl, ↓reduceIte, show ¬ (n + 1 ≤ n) by omega]
        rw [hn]
        exact hbc.1
    · by_cases hin : i < n
      · simp only [show i ≤ n by omega, show i + 1 ≤ n by omega, ↓reduceIte]
        exact hsw i hin
      · have hi' : i = n := by omega
        rw [hi']
        simp only [le_refl, ↓reduceIte, show ¬ (n + 1 ≤ n) by omega]
        rw [hn]
        exact hbc.2
    · simp [h0]
    · simp only [show ¬ (n + 1 ≤ n) by omega, ↓reduceIte]

/-- **From an empty stack, the stacks stay shorter than `2|P|`** under (H): a run without internal
switches from an empty stack whose last stack had `2|P|` letters or more would show, by Lemma
7.7(3), that `P` violates (H). -/
theorem Leads.length_stack_lt [Fintype ι] (hH : SatisfiesH P R) {x y : Situation ι}
    (h : Leads P R x y) (hx : x.state.AtPlace P R) (hx₀ : x.stack = []) :
    y.stack.length < 2 * sizeOnR P R := by
  obtain ⟨s, n, hs, hsw, h0, hn⟩ := h.exists_run hx
  by_contra hlen
  refine hs.not_satisfiesH hsw (Nat.zero_le n) le_rfl ?_ hH
  rw [h0, hn, hx₀]
  simp only [List.length_nil, Nat.zero_add]
  omega

end Leads

end AddressAutomaton

open AddressAutomaton

/-! ## The routes and their transfers -/

/-- **The transfers reached along routes** from the occurrence `o₀` of `Γ` (the routes of the
proofs of rows 9 and 12): `ReachedTransfer P R Γ o₀ d o F` when a route that alternates links and
turns leads from `o₀` to the occurrence `o`, entered (`↓`) or to be left (`↑`), with the composite
transfer `F`. -/
inductive ReachedTransfer (P : ι → Clause Symbol) (R : Symbol → Prop)
    (Γ : TranscendentalSyntax.Interaction ι) (o₀ : Occurrence) :
    Direction → Occurrence → Transfer Symbol → Prop
  /-- The start, at `o₀` in both directions, with the transfer that reads the root. -/
  | start (d : Direction) : ReachedTransfer P R Γ o₀ d o₀ (Transfer.read [])
  /-- A link, from an occurrence to be left to the occurrence linked to it, entered. -/
  | link {o o' : Occurrence} {F : Transfer Symbol} :
      ReachedTransfer P R Γ o₀ .up o F → Γ.Linked o o' → ReachedTransfer P R Γ o₀ .down o' F
  /-- A turn, from an entered occurrence `(n, p)` to another position `p'` on `R` of its
  instance, with the transfer of the turn composed after the transfer so far. -/
  | turn {n p p' : Nat} {j : ι} {F F' : Transfer Symbol} :
      ReachedTransfer P R Γ o₀ .down ⟨n, p⟩ F → Γ.instances[n]? = some j →
      PositionOn P R j p' → p' ≠ p →
      Transfer.andThen F (turnTransfer (argAt P j p) (argAt P j p')) = some F' →
      ReachedTransfer P R Γ o₀ .up ⟨n, p'⟩ F'

section Routes

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}
  {o₀ : Occurrence}

/-- **The occurrences reached lie on `R`**, when `o₀` does. -/
theorem ReachedTransfer.positionOn (hΓ : IsMatching P R Γ)
    (h₀ : ∃ j₀, Γ.instances[o₀.inst]? = some j₀ ∧ PositionOn P R j₀ o₀.pos) {d : Direction}
    {o : Occurrence} {F : Transfer Symbol} (h : ReachedTransfer P R Γ o₀ d o F) :
    ∃ j, Γ.instances[o.inst]? = some j ∧ PositionOn P R j o.pos := by
  cases h with
  | start => exact h₀
  | link _ hl =>
    obtain ⟨a, a', -, ha', hR, hc⟩ := hΓ.partners_of_linked hl
    obtain ⟨j, hj, hja⟩ := exists_of_literal_eq_some ha'
    exact ⟨j, hj, a', hja, hc.2.1 ▸ hR⟩
  | turn _ hj hp' _ _ => exact ⟨_, hj, hp'⟩

/-- **Transfers compute values** (the proof of row 9, part *Transfers*): under a unifier `θ` of
the matching `Γ`, the transfer reached at `o` maps the value of the argument at `o₀` to the value
of the argument at `o`. -/
theorem ReachedTransfer.apply_eq (hΓ : IsMatching P R Γ)
    (h₀ : ∃ j₀, Γ.instances[o₀.inst]? = some j₀ ∧ PositionOn P R j₀ o₀.pos)
    {θ : Nat → Term Symbol} (hθ : Solves (Γ.equations P) θ) {v₀ : Term Symbol}
    (hv₀ : (Γ.argument P o₀).map (·.subst θ) = some v₀) {d : Direction} {o : Occurrence}
    {F : Transfer Symbol} (h : ReachedTransfer P R Γ o₀ d o F) :
    Transfer.apply F v₀ = (Γ.argument P o).map (·.subst θ) := by
  induction h with
  | start => exact hv₀.symm
  | @link o o' F _ hl ih =>
    rw [ih]
    obtain ⟨a, a', ha, ha', -, -⟩ := hΓ.partners_of_linked hl
    have h₁ : Γ.argument P o = some (a.arg.rename (slot o.inst)) :=
      Interaction.argument_eq_some.mpr ⟨a, ha, rfl⟩
    have h₂ : Γ.argument P o' = some (a'.arg.rename (slot o'.inst)) :=
      Interaction.argument_eq_some.mpr ⟨a', ha', rfl⟩
    rw [h₁, h₂]
    simp only [Option.map_some, Option.some.injEq]
    rcases hl with hm | hm
    · exact Interaction.solves_equations_iff.mp hθ _ hm _ _ h₁ h₂
    · exact (Interaction.solves_equations_iff.mp hθ _ hm _ _ h₂ h₁).symm
  | @turn n p p' j F F' hF hj hp' _ hand ih =>
    obtain ⟨j₁, hj₁, hp⟩ := hF.positionOn hΓ h₀
    have hjj : j₁ = j := Option.some.inj (hj₁.symm.trans hj)
    subst hjj
    obtain ⟨a, ha, -⟩ := hp
    obtain ⟨a', ha', -⟩ := hp'
    have h₁ : Γ.argument P ⟨n, p⟩ = some ((argAt P j₁ p).rename (slot n)) := by
      rw [argument_of_literalAt hj₁ ha, argAt_of_literalAt ha]
    have h₂ : Γ.argument P ⟨n, p'⟩ = some ((argAt P j₁ p').rename (slot n)) := by
      rw [argument_of_literalAt hj ha', argAt_of_literalAt ha']
    simp only [h₁, Option.map_some] at ih
    simp only [h₂, Option.map_some]
    rw [Transfer.apply_andThen ih hand, Term.subst_rename, Term.subst_rename]
    exact apply_turnTransfer _ fun _ _ => Transfer.andThen_ne_var hand

/-! ## The runs of the leaves -/

variable (P R) in
/-- **The runs that read a leaf** `x`, at the address `ω` of the output of a transfer from the
root of the position `p₀` of `j₀` to the root of the position `p` of `j`, with the direction `d`
(the paper's run of an entry):
* a symbol leaf `c`, by a run without internal switches from a place of `c` in an argument on `R`,
  with the empty stack, to the root of `p`, with the stack `ω.reverse`;
* an address leaf `α`, by a run from the root of `p₀`, with the stack `α.reverse`, to a place with
  the empty stack, followed by a run from there to the root of `p`, with the stack `ω.reverse`;
* never a variable; and a pair is not a leaf.

A stack lists the letters still to descend, from the root down, so the stack `ω.reverse` holds
the address `ω`, read from the place up. -/
def LeafPaths (j₀ : ι) (p₀ : Nat) (j : ι) (p : Nat) (d : Direction) (ω : Address) :
    Transfer Symbol → Prop
  | .var _ => False
  | .symbol (.inl c) => ∃ s : Situation ι, s.stack = [] ∧
      PositionOn P R s.state.index s.state.pos ∧
      subtermAt (argAt P s.state.index s.state.pos) s.state.addr = some (.symbol c) ∧
      Leads P R s ⟨⟨j, p, [], d⟩, ω.reverse⟩
  | .symbol (.inr α) => ∃ (d₀ : Direction) (s : Situation ι), s.stack = [] ∧
      s.state.AtPlace P R ∧ Leads P R ⟨⟨j₀, p₀, [], d₀⟩, α.reverse⟩ s ∧
      Leads P R s ⟨⟨j, p, [], d⟩, ω.reverse⟩
  | .pair _ _ => True

/-- **The runs of a leaf go on** along a run from the root of `p`, with the stack `ω.reverse`, to
the root of `p'`, with the stack `ω'.reverse`. -/
theorem LeafPaths.trans {j₀ j j' : ι} {p₀ p p' : Nat} {d d' : Direction} {ω ω' : Address}
    {x : Transfer Symbol} (h : LeafPaths P R j₀ p₀ j p d ω x)
    (hl : Leads P R ⟨⟨j, p, [], d⟩, ω.reverse⟩ ⟨⟨j', p', [], d'⟩, ω'.reverse⟩) :
    LeafPaths P R j₀ p₀ j' p' d' ω' x := by
  rcases x with _ | (c | α) | _
  · exact False.elim h
  · obtain ⟨s, hs, hp, hc, h⟩ := h
    exact ⟨s, hs, hp, hc, Relation.ReflTransGen.trans h hl⟩
  · obtain ⟨d₀, s, hs, hpl, h₁, h₂⟩ := h
    exact ⟨d₀, s, hs, hpl, h₁, Relation.ReflTransGen.trans h₂ hl⟩
  · trivial

/-- **Every leaf of a transfer reached is read by runs** (the proof of row 9, part *Bounded
transfers*): at the start, the address leaf `[]` by the empty run; along a link, by the runs of
the leaf and a crossing; along a turn, a symbol leaf of the turn's own transfer, a symbol of the
next argument, by an ascent from its place to the root; a leaf of the earlier transfer at the
place that the turn reads or below it, by its runs followed by a descent, an external switch
and an ascent (`leads_turn`); and, when the turn reads a place strictly below an address leaf of
the earlier transfer, the new address leaf, by the runs of that leaf with the rest of the address
put below their stacks, which reach the empty stack at the place of the variable, followed by
the switch and the ascent. -/
theorem ReachedTransfer.leafPaths (hΓ : IsMatching P R Γ) {j₀ : ι}
    (hj₀ : Γ.instances[o₀.inst]? = some j₀) (hp₀ : PositionOn P R j₀ o₀.pos) {d : Direction}
    {o : Occurrence} {F : Transfer Symbol} (h : ReachedTransfer P R Γ o₀ d o F) :
    ∀ {j : ι}, Γ.instances[o.inst]? = some j → ∀ {ω : Address} {x : Transfer Symbol},
      subtermAt F ω = some x → LeafPaths P R j₀ o₀.pos j o.pos d ω x := by
  induction h with
  | start d =>
    intro j hj ω x hx
    obtain rfl : j = j₀ := Option.some.inj (hj.symm.trans hj₀)
    obtain ⟨rfl, rfl⟩ := subtermAt_of_height_zero rfl hx
    exact ⟨d, ⟨⟨j, o₀.pos, [], d⟩, []⟩, rfl, ⟨hp₀, _, rfl⟩, Relation.ReflTransGen.refl,
      Relation.ReflTransGen.refl⟩
  | @link o o' F _ hl ih =>
    intro j' hj' ω x hx
    obtain ⟨a, a', ha, ha', hR, hc⟩ := hΓ.partners_of_linked hl
    obtain ⟨j, hj, hja⟩ := exists_of_literal_eq_some ha
    have hja' : literalAt P j' o'.pos = some a' := by
      rw [← literal_eq_literalAt hj']
      exact ha'
    exact (ih hj hx).trans (leads_crossing hja hja' hR hc _)
  | @turn n p p' j F F' hF hj hp' hne hand ih =>
    intro j' hj' ω x hx
    obtain rfl : j' = j := Option.some.inj (hj'.symm.trans hj)
    obtain ⟨j₁, hj₁, hp⟩ := hF.positionOn hΓ ⟨j₀, hj₀, hp₀⟩
    obtain rfl : j₁ = j' := Option.some.inj (hj₁.symm.trans hj)
    by_cases hpair' : ∃ l r, x = .pair l r
    · obtain ⟨l, r, rfl⟩ := hpair'
      trivial
    have hpair : ∀ l r, x ≠ .pair l r := fun l r h => hpair' ⟨l, r, h⟩
    rcases Transfer.andThen_leaf hand hx hpair with ⟨hG, hne'⟩ |
      ⟨ζ, ω₂, ω₁, K, rfl, hG, hK, hKζ⟩
    · -- a leaf of the transfer of the turn: a symbol of the next argument
      rcases x with y | (c | α) | _
      · exact absurd hG (Transfer.andThen_ne_var hand)
      · have hc := turnTransfer_sym hG
        exact ⟨⟨⟨j₁, p', ω, .up⟩, []⟩, rfl, hp', hc, by
          simpa using leads_ascend_root (ξ := []) hp' hc⟩
      · exact absurd rfl (hne' α)
      · exact absurd rfl (hpair _ _)
    · obtain ⟨y, hy₂, hy₁⟩ := turnTransfer_read hG
      rcases Transfer.atAddr_spec hK with hs | ⟨ζ', ω₃, α, rfl, -, hα, rfl⟩
      · -- below a leaf of the earlier transfer
        have hx' : subtermAt F (ζ ++ ω₁) = some x := by
          rw [subtermAt_append, hs]
          exact hKζ
        exact (ih hj hx').trans (leads_turn hp hp' (Ne.symm hne) hy₁ hy₂ ζ)
      · -- below an address leaf of the earlier transfer
        obtain ⟨rfl, rfl⟩ := subtermAt_of_height_zero rfl hKζ
        obtain ⟨d₀, s, -, -, h₁, h₂⟩ := ih hj hα
        refine ⟨d₀, ⟨⟨j₁, p, ζ' ++ ω₃, .down⟩, []⟩, rfl, ⟨hp, _, hy₁⟩, ?_, ?_⟩
        · have e₁ := Leads.pushBottom h₁ ζ'.reverse
          have e₂ := Leads.pushBottom h₂ ζ'.reverse
          have e₃ := leads_descend_root (ξ := []) hp hy₁
          simp only [pushBottom, List.append_nil, List.reverse_append] at e₁ e₂ e₃
          rw [List.reverse_append]
          exact Relation.ReflTransGen.trans e₁ (Relation.ReflTransGen.trans e₂ e₃)
        · have e₄ := leads_switch hp hp' (Ne.symm hne) hy₁ hy₂ []
          have e₅ := leads_ascend_root (ξ := []) hp' hy₂
          simp only [List.append_nil] at e₅
          exact Relation.ReflTransGen.trans e₄ e₅

/-! ## Bounded transfers -/

variable (P R) in
/-- **The bound on a leaf** at the address `ω` of the output of a transfer (the proof of row 9,
part *Bounded transfers*): the address `ω`, and the address that an address leaf reads, are
shorter than `2|P|`; a symbol leaf writes a symbol of an argument on `R`; and no leaf is a
variable. -/
def LeafBound [Fintype ι] (ω : Address) : Transfer Symbol → Prop
  | .var _ => False
  | .symbol (.inl c) => ω.length < 2 * sizeOnR P R ∧
      ∃ j p ω', PositionOn P R j p ∧ subtermAt (argAt P j p) ω' = some (.symbol c)
  | .symbol (.inr α) => ω.length < 2 * sizeOnR P R ∧ α.length < 2 * sizeOnR P R
  | .pair _ _ => True

/-- **Leaves read by runs are bounded** under (H): by Lemma 7.7(3), from the empty stack the
stacks stay shorter than `2|P|`; for the address that a leaf reads, along the run read
backwards. -/
theorem LeafPaths.leafBound [Fintype ι] (hH : SatisfiesH P R) {j₀ j : ι} {p₀ p : Nat}
    {d : Direction} {ω : Address} {x : Transfer Symbol} (h : LeafPaths P R j₀ p₀ j p d ω x) :
    LeafBound P R ω x := by
  rcases x with _ | (c | α) | _
  · exact False.elim h
  · obtain ⟨s, hs, hp, hc, hl⟩ := h
    refine ⟨?_, _, _, _, hp, hc⟩
    simpa using hl.length_stack_lt hH ⟨hp, _, hc⟩ hs
  · obtain ⟨d₀, s, hs, hpl, h₁, h₂⟩ := h
    refine ⟨by simpa using h₂.length_stack_lt hH hpl hs, ?_⟩
    simpa [flipDir] using h₁.flipDir.length_stack_lt hH hpl hs
  · trivial

/-- **Bounded transfers** (the proof of row 9 of Theorem 7.12, part *Bounded transfers*): under
(H), every leaf of a transfer reached from an occurrence `o₀` on `R` of a matching is bounded: it
sits at an address shorter than `2|P|`, it reads an address shorter than `2|P|` or writes a symbol
of an argument on `R`, and it is not a variable. -/
theorem ReachedTransfer.leafBound [Fintype ι] (hH : SatisfiesH P R) (hΓ : IsMatching P R Γ)
    {j₀ : ι} (hj₀ : Γ.instances[o₀.inst]? = some j₀) (hp₀ : PositionOn P R j₀ o₀.pos)
    {d : Direction} {o : Occurrence} {F : Transfer Symbol} (h : ReachedTransfer P R Γ o₀ d o F)
    {j : ι} (hj : Γ.instances[o.inst]? = some j) {ω : Address} {x : Transfer Symbol}
    (hx : subtermAt F ω = some x) : LeafBound P R ω x :=
  (h.leafPaths hΓ hj₀ hp₀ hj hx).leafBound hH

end Routes

end Matchings
end Contraction
