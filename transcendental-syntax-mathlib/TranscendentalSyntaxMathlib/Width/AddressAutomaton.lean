import TranscendentalSyntaxMathlib.Width.CycleRankOne

/-!
# The address automaton

Definition 7.6, "Address automaton" (RES-076), and Lemma 7.7(1), "Address pumping" (RES-077), of
Paper IV (Resources) at main 67ceca11, Section 7.3 ("Address pumping"). Part (2) of the lemma is in
`Width/RunMatchings.lean`.

* **Places and states** (`PlaceOn`, `AddressAutomaton.State`): a place `(r, ω)` of `P` on `R` is a
  position `r = (j, p)` on `R` with an address `ω` of its argument `t_r`; a state is a place with a
  direction, `↓` or `↑`. A finite programme has at most `2|P|` states (`states`,
  `card_states_le`): a term has as many addresses as nodes (`length_addresses`, `mem_addresses`),
  and `|P|` is the sum of the sizes of the arguments on `R` (`sizeOnR`).
* **Transitions and runs** (`Situation`, `Transition`, `IsRun`): a situation is a state with an
  address, its stack. The transitions are the descents, ascents, crossings and switches of
  Definition 7.6. A run of length `n` is a sequence `s 0, …, s n` of situations, the first at a
  state, each obtained from the one before by a transition. It is closed (`IsClosed`) when its first
  and last states are equal.
* **Kinds of transitions.** The directions of its two states tell the kind of a transition:
  * a crossing goes from `↑` to `↓` (`IsCrossing`, `Transition.crossing_spec`);
  * a switch goes from `↓` to `↑` (`Transition.switch_spec`); it is internal when it stays at one
    position (`IsInternalSwitch`, `NoInternalSwitch`);
  * descents and ascents keep the direction (`Transition.of_dir_eq`).
* **Realisation and denotation** (`Realises`, `denote`). A matching realises a run when each
  situation is given an instance of the index of its position, the same along each visit, so that
  each crossing follows a link between the instances before and after it. Under a substitution `θ`,
  a situation `((r, ω, ·), ω')` given the instance `γ` denotes `t_r^γ[θ]|_{ωω'}`, when it exists.
* **Lemma 7.7(1)** (`Transition.denote_eq`, `Realises.denote_eq`): in a run realised by an
  interaction with a unifier `θ`, every transition keeps the denoted subterm. So either all the
  situations denote one subterm, or none denotes one. The paper takes a matching and a ground
  unifier; the proof uses only that `θ` solves the equations of the links that the crossings
  follow, so any interaction and any unifier will do.

**Addresses.** The library reads an address from the place up to the root (`Address`,
`subtermAt`). So the paper's address `ωι` of a place is `ι :: ω` here, and the paper's letters `1`
and `2` are `false` and `true`. A stack is kept in the paper's order, from the place down, so that a
descent pops and an ascent pushes at its front. The address `ωω'` of the paper's denotation, at the
place `ω` with the stack `ω'`, is `ω'.reverse ++ ω` (`subtermAt_append`).

Uses, from the core: `Interaction` with `instances`, `literal`, `argument`, `equations` and
`Linked`; `Literal.Complementary`; `slot`, `Term.rename`, `Term.subst`, `nodes`, `height`;
`Interaction.argument_eq_some`, `Interaction.solves_equations_iff`. From this package:
`Width/Rounds.lean` (`Address`, `subtermAt`, `subtermAt_cons_eq_some`, `length_add_height_le`),
`Width/TreeCoverings.lean` (`subtermAt_rename`), `Width/RouteFlows.lean` (`literalAt`,
`PositionOn`, `literal_eq_literalAt`), `Width/OneSymbolData.lean` (`argAt`) and
`Width/CycleRankOne.lean` (`positionsOnR`, `mem_positionsOnR`, `sizeOnR`, `argAt_of_literalAt`).
From Mathlib: `Finset.card_biUnion_le`, `Finset.card_le_two`, `Finset.sum_le_sum`,
`Finset.sum_const_nat`, `Finset.sum_add_distrib`, `List.toFinset_card_le`,
`List.eq_nil_or_concat'`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork ResourceOverlay FiniteUnification
open scoped BigOperators

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Addresses -/

section Addresses

/-- **An address read in two parts**: the subterm at `β ++ α` is the subterm, at `β`, of the
subterm at `α`, addresses being read from the place up to the root. -/
theorem subtermAt_append (t : Term Symbol) (β α : Address) :
    subtermAt t (β ++ α) = (subtermAt t α).bind fun u => subtermAt u β := by
  induction β with
  | nil => simp [subtermAt]
  | cons b β ih => simp only [List.cons_append, subtermAt, ih, Option.bind_assoc]

/-- **Substitution and subterms**: at an address of `t`, the subterm of `t[θ]` is the subterm of
`t`, substituted. -/
theorem subtermAt_subst (θ : Nat → Term Symbol) {t : Term Symbol} :
    ∀ {α : Address} {u : Term Symbol}, subtermAt t α = some u →
      subtermAt (t.subst θ) α = some (u.subst θ)
  | [], u, h => by
    simp only [subtermAt, Option.some.injEq] at h ⊢
    rw [h]
  | b :: α, u, h => by
    obtain ⟨l, r, hα, rfl⟩ := subtermAt_cons_eq_some.mp h
    rw [subtermAt, subtermAt_subst θ hα]
    cases b <;> rfl

/-- At an address of `t`, the subterm of `t` renamed by `f` and substituted by `θ` is the subterm
of `t`, renamed and substituted. -/
theorem subtermAt_rename_subst (f : Nat → Nat) (θ : Nat → Term Symbol) {t u : Term Symbol}
    {α : Address} (h : subtermAt t α = some u) :
    subtermAt ((t.rename f).subst θ) α = some ((u.rename f).subst θ) :=
  subtermAt_subst θ (by rw [subtermAt_rename, h]; rfl)

/-- **The addresses of a term**, read from the place up to the root: the root, then those of the
left child and of the right child, each ending with the letter of its child. -/
def addresses : Term Symbol → List Address
  | .var _ => [[]]
  | .symbol _ => [[]]
  | .pair l r => [] :: ((addresses l).map (· ++ [false]) ++ (addresses r).map (· ++ [true]))

/-- A term has as many addresses as nodes. -/
theorem length_addresses : ∀ t : Term Symbol, (addresses t).length = nodes t
  | .var _ => rfl
  | .symbol _ => rfl
  | .pair l r => by
    simp only [addresses, List.length_cons, List.length_append, List.length_map,
      length_addresses l, length_addresses r, nodes]
    omega

/-- The subterm of a pair at an address of one of its children, the letter of the child last. -/
theorem subtermAt_pair_append (l r : Term Symbol) (b : Bool) (α : Address) :
    subtermAt (.pair l r) (α ++ [b]) = subtermAt (if b then r else l) α := by
  rw [subtermAt_append]
  cases b <;> rfl

/-- A term of height `0`, a variable or a symbol, has a subterm only at the root. -/
theorem eq_nil_of_subtermAt_eq_some {t u : Term Symbol} {α : Address} (ht : height t = 0)
    (h : subtermAt t α = some u) : α = [] := by
  have := length_add_height_le h
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- **The addresses of a term** are the addresses at which it has a subterm. -/
theorem mem_addresses : ∀ {t : Term Symbol} {α : Address},
    α ∈ addresses t ↔ ∃ u, subtermAt t α = some u
  | .var _, _ => by
    simp only [addresses, List.mem_singleton]
    exact ⟨fun h => by subst h; exact ⟨_, rfl⟩, fun ⟨_, h⟩ => eq_nil_of_subtermAt_eq_some rfl h⟩
  | .symbol _, _ => by
    simp only [addresses, List.mem_singleton]
    exact ⟨fun h => by subst h; exact ⟨_, rfl⟩, fun ⟨_, h⟩ => eq_nil_of_subtermAt_eq_some rfl h⟩
  | .pair l r, α => by
    simp only [addresses, List.mem_cons, List.mem_append, List.mem_map]
    constructor
    · rintro (rfl | ⟨α', h, rfl⟩ | ⟨α', h, rfl⟩)
      · exact ⟨_, rfl⟩
      · rw [subtermAt_pair_append]
        exact mem_addresses.mp h
      · rw [subtermAt_pair_append]
        exact mem_addresses.mp h
    · rintro ⟨u, hu⟩
      rcases List.eq_nil_or_concat' α with rfl | ⟨α', b, rfl⟩
      · exact Or.inl rfl
      · rw [subtermAt_pair_append] at hu
        cases b
        · exact Or.inr (Or.inl ⟨α', mem_addresses.mpr ⟨u, hu⟩, rfl⟩)
        · exact Or.inr (Or.inr ⟨α', mem_addresses.mpr ⟨u, hu⟩, rfl⟩)

end Addresses

/-! ## Places -/

/-- **A place** `(r, ω)` of `P` on `R` (Section 7.3, before Definition 7.6): a position `r = (j, p)`
on `R`, with an address `ω` at which its argument `t_r` has a subterm. -/
def PlaceOn (P : ι → Clause Symbol) (R : Symbol → Prop) (j : ι) (p : Nat) (ω : Address) : Prop :=
  PositionOn P R j p ∧ ∃ u, subtermAt (argAt P j p) ω = some u

namespace AddressAutomaton

/-! ## States, situations and transitions -/

/-- The direction of a state: `↓`, towards a variable, or `↑`, towards the root. -/
inductive Direction where
  /-- `↓`, down. -/
  | down
  /-- `↑`, up. -/
  | up
  deriving DecidableEq

/-- **A state** of the address automaton (Definition 7.6): the place `(r, ω)` of the position
`r = (index, pos)` and the address `addr`, with a direction. -/
structure State (ι : Type u) where
  /-- The index `j(r)` of the position. -/
  index : ι
  /-- The position in the clause of the index. -/
  pos : Nat
  /-- The address `ω` of the place, read upwards. -/
  addr : Address
  /-- The direction. -/
  dir : Direction

/-- **A situation** (Definition 7.6): a state with an address, its stack, read from the place down,
so that its front is the letter just below the place. -/
structure Situation (ι : Type u) where
  /-- The state. -/
  state : State ι
  /-- The stack. -/
  stack : Address

section Definitions

variable (P : ι → Clause Symbol) (R : Symbol → Prop)

/-- The state `x` lies at a place of `P` on `R`. -/
def State.AtPlace (x : State ι) : Prop :=
  PlaceOn P R x.index x.pos x.addr

/-- **The transitions** of the address automaton of `P` on `R` (Definition 7.6), for a letter `b`,
the paper's `ι ∈ {1, 2}`:
* a descent `((r, ω, ↓), ιω') → ((r, ωι, ↓), ω')`, when `t_r|_ω` is a pair;
* an ascent `((r, ωι, ↑), ω') → ((r, ω, ↑), ιω')`;
* a crossing `((r, Λ, ↑), ω') → ((r', Λ, ↓), ω')`, when `r ⋈ r'`: the literals at `r` and `r'` are
  complementary, of a symbol in `R`, as for the links of a matching (`IsMatching`);
* a switch `((r, ω, ↓), ω') → ((r', ω'', ↑), ω')`, when `j(r) = j(r')`, `(r, ω) ≠ (r', ω'')`, and
  `t_r|_ω` and `t_{r'}|_{ω''}` are one variable.

Each starts at a state, a place with a direction (`Transition.atPlace_left`), and ends at one
(`Transition.atPlace_right`). -/
inductive Transition : Situation ι → Situation ι → Prop
  /-- A descent. -/
  | descent {j : ι} {p : Nat} {ω β : Address} {b : Bool} {l r : Term Symbol}
      (hp : PositionOn P R j p) (hω : subtermAt (argAt P j p) ω = some (.pair l r)) :
      Transition ⟨⟨j, p, ω, .down⟩, b :: β⟩ ⟨⟨j, p, b :: ω, .down⟩, β⟩
  /-- An ascent. -/
  | ascent {j : ι} {p : Nat} {ω β : Address} {b : Bool} (h : PlaceOn P R j p (b :: ω)) :
      Transition ⟨⟨j, p, b :: ω, .up⟩, β⟩ ⟨⟨j, p, ω, .up⟩, b :: β⟩
  /-- A crossing. -/
  | crossing {j j' : ι} {p p' : Nat} {β : Address} {a a' : Literal Symbol}
      (ha : literalAt P j p = some a) (ha' : literalAt P j' p' = some a') (hR : R a.symbol)
      (hc : a.Complementary a') :
      Transition ⟨⟨j, p, [], .up⟩, β⟩ ⟨⟨j', p', [], .down⟩, β⟩
  /-- A switch. -/
  | switch {j : ι} {p p' : Nat} {ω ω' β : Address} {y : Nat} (hp : PositionOn P R j p)
      (hp' : PositionOn P R j p') (hne : (p, ω) ≠ (p', ω'))
      (hy : subtermAt (argAt P j p) ω = some (.var y))
      (hy' : subtermAt (argAt P j p') ω' = some (.var y)) :
      Transition ⟨⟨j, p, ω, .down⟩, β⟩ ⟨⟨j, p', ω', .up⟩, β⟩

/-- **A run** of `P` on `R` of length `n` (Definition 7.6): the situations `s 0, …, s n`, the first
at a state, each obtained from the one before by a transition. -/
def IsRun (s : Nat → Situation ι) (n : Nat) : Prop :=
  (s 0).state.AtPlace P R ∧ ∀ i < n, Transition P R (s i) (s (i + 1))

/-- **The subterm that a situation denotes** (Section 7.3, after Definition 7.6): under the
substitution `θ`, the situation `((r, ω, ·), ω')` given the instance `γ` denotes
`t_r^γ[θ]|_{ωω'}`, when it exists. Here `t_r^γ` is the argument at `r` renamed by `γ`, and `ωω'` is
`ω'.reverse ++ ω`. -/
def denote (θ : Nat → Term Symbol) (γ : Nat) (x : Situation ι) : Option (Term Symbol) :=
  subtermAt (((argAt P x.state.index x.state.pos).rename (slot γ)).subst θ)
    (x.stack.reverse ++ x.state.addr)

end Definitions

/-- A run of length `n` is **closed** when its first and last states are equal. -/
def IsClosed (s : Nat → Situation ι) (n : Nat) : Prop :=
  (s n).state = (s 0).state

/-- A transition is a **crossing** when it goes from a state `↑` to a state `↓`; only the
crossings of Definition 7.6 do (`Transition.crossing_spec`). -/
def IsCrossing (x y : Situation ι) : Prop :=
  x.state.dir = .up ∧ y.state.dir = .down

/-- Whether a transition is a crossing is read off the directions of its states. -/
instance (x y : Situation ι) : Decidable (IsCrossing x y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- An **internal switch** goes from a state `↓` to a state `↑` at the same position. A transition
from `↓` to `↑` is a switch, which stays at one index (`Transition.switch_spec`), so the switch
`((r, ω, ↓), ω') → ((r', ω'', ↑), ω')` is internal exactly when `r = r'`. -/
def IsInternalSwitch (x y : Situation ι) : Prop :=
  x.state.dir = .down ∧ y.state.dir = .up ∧ y.state.index = x.state.index ∧
    y.state.pos = x.state.pos

/-- A run of length `n` **without internal switches**. -/
def NoInternalSwitch (s : Nat → Situation ι) (n : Nat) : Prop :=
  ∀ i < n, ¬ IsInternalSwitch (s i) (s (i + 1))

/-- **A matching realises a run** of length `n` (Section 7.3, after Definition 7.6): each situation
`i ≤ n` is given an instance `γ i` of `Γ`, of the index of its position. The instance is the same
along each visit, a maximal segment without crossings. Each crossing, from `(r, Λ, ↑)` to
`(r', Λ, ↓)`, follows a link of `Γ` between the occurrence of `r` in the instance of the visit
before it and the occurrence of `r'` in the instance of the visit after it. -/
structure Realises (Γ : TranscendentalSyntax.Interaction ι) (s : Nat → Situation ι) (n : Nat)
    (γ : Nat → Nat) : Prop where
  /-- Each situation is given an instance of the index of its position. -/
  index : ∀ i ≤ n, Γ.instances[γ i]? = some (s i).state.index
  /-- A transition that is not a crossing stays in one visit, and so in one instance. -/
  visit : ∀ i < n, ¬ IsCrossing (s i) (s (i + 1)) → γ (i + 1) = γ i
  /-- A crossing follows a link between the instances of the visits before and after it. -/
  link : ∀ i < n, IsCrossing (s i) (s (i + 1)) →
    Γ.Linked ⟨γ i, (s i).state.pos⟩ ⟨γ (i + 1), (s (i + 1)).state.pos⟩

/-! ## The kinds of transitions -/

section Kinds

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

/-- A transition starts at a state. -/
theorem Transition.atPlace_left {x y : Situation ι} (h : Transition P R x y) :
    x.state.AtPlace P R := by
  cases h with
  | descent hp hω => exact ⟨hp, _, hω⟩
  | ascent h => exact h
  | crossing ha _ hR _ => exact ⟨⟨_, ha, hR⟩, _, rfl⟩
  | switch hp _ _ hy _ => exact ⟨hp, _, hy⟩

/-- A transition ends at a state. -/
theorem Transition.atPlace_right {x y : Situation ι} (h : Transition P R x y) :
    y.state.AtPlace P R := by
  cases h with
  | @descent j p ω β b l r hp hω =>
    exact ⟨hp, if b then r else l, by rw [subtermAt, hω]; rfl⟩
  | ascent h =>
    obtain ⟨hp, u, hu⟩ := h
    obtain ⟨l, r, hl, -⟩ := subtermAt_cons_eq_some.mp hu
    exact ⟨hp, _, hl⟩
  | crossing _ ha' hR hc => exact ⟨⟨_, ha', hc.2.1 ▸ hR⟩, _, rfl⟩
  | switch _ hp' _ _ hy' => exact ⟨hp', _, hy'⟩

/-- Every situation of a run is at a state. -/
theorem IsRun.atPlace {s : Nat → Situation ι} {n : Nat} (hs : IsRun P R s n) :
    ∀ i ≤ n, (s i).state.AtPlace P R
  | 0, _ => hs.1
  | i + 1, hi => (hs.2 i (by omega)).atPlace_right

/-- **The transitions within one direction** are the descents and the ascents: they stay at one
position, and a descent goes one level down, an ascent one level up. -/
theorem Transition.of_dir_eq {x y : Situation ι} (h : Transition P R x y)
    (hd : y.state.dir = x.state.dir) :
    y.state.index = x.state.index ∧ y.state.pos = x.state.pos ∧
      (x.state.dir = .down → y.state.addr.length = x.state.addr.length + 1) ∧
      (x.state.dir = .up → y.state.addr.length + 1 = x.state.addr.length) := by
  cases h with
  | descent =>
    refine ⟨rfl, rfl, fun _ => rfl, fun h => ?_⟩
    simp at h
  | ascent =>
    refine ⟨rfl, rfl, fun h => ?_, fun _ => rfl⟩
    simp at h
  | crossing => simp at hd
  | switch => simp at hd

/-- **A transition that is not a crossing stays at one index**: it is a descent, an ascent or a
switch. -/
theorem Transition.index_eq {x y : Situation ι} (h : Transition P R x y)
    (hc : ¬ IsCrossing x y) : y.state.index = x.state.index := by
  cases h with
  | descent => rfl
  | ascent => rfl
  | crossing => exact absurd ⟨rfl, rfl⟩ hc
  | switch => rfl

/-- A transition from a state `↑` that is not a crossing ends at a state `↑`. -/
theorem dir_up_of_not_crossing {x y : Situation ι} (hc : ¬ IsCrossing x y)
    (hx : x.state.dir = .up) : y.state.dir = .up := by
  cases hy : y.state.dir
  · exact absurd ⟨hx, hy⟩ hc
  · rfl

/-- **The crossings**: a transition from a state `↑` to a state `↓` is a crossing, from a root to a
root, with the same stack, between partners. -/
theorem Transition.crossing_spec {x y : Situation ι} (h : Transition P R x y)
    (hc : IsCrossing x y) :
    x.state.addr = [] ∧ y.state.addr = [] ∧ y.stack = x.stack ∧
      ∃ a a', literalAt P x.state.index x.state.pos = some a ∧
        literalAt P y.state.index y.state.pos = some a' ∧ R a.symbol ∧ a.Complementary a' := by
  obtain ⟨hx, hy⟩ := hc
  cases h with
  | descent => exact nomatch hx
  | ascent => exact nomatch hy
  | crossing ha ha' hR hc => exact ⟨rfl, rfl, rfl, _, _, ha, ha', hR, hc⟩
  | switch => exact nomatch hx

/-- **The switches**: a transition from a state `↓` to a state `↑` is a switch. It stays at one
index, and it moves to another position unless it is internal. -/
theorem Transition.switch_spec {x y : Situation ι} (h : Transition P R x y)
    (hx : x.state.dir = .down) (hy : y.state.dir = .up) :
    y.state.index = x.state.index ∧ (¬ IsInternalSwitch x y → y.state.pos ≠ x.state.pos) := by
  cases h with
  | descent => exact nomatch hy
  | ascent => exact nomatch hx
  | crossing => exact nomatch hx
  | switch => exact ⟨rfl, fun hi he => hi ⟨rfl, rfl, rfl, he⟩⟩

end Kinds

/-! ## Lemma 7.7(1): every transition keeps the denoted subterm -/

section Denotation

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}
  {θ : Nat → Term Symbol}

/-- The argument of an occurrence of `Γ` whose instance has the index `j`, at a position of `j`
that holds the literal `a`, is the argument of `a` renamed by the instance. -/
theorem argument_of_literalAt {o : Occurrence} {j : ι} {a : Literal Symbol}
    (hj : Γ.instances[o.inst]? = some j) (ha : literalAt P j o.pos = some a) :
    Γ.argument P o = some (a.arg.rename (slot o.inst)) :=
  Interaction.argument_eq_some.mpr ⟨a, by rw [literal_eq_literalAt hj, ha], rfl⟩

/-- **Lemma 7.7(1), one transition**: let `θ` solve the equations of `Γ`, and give the two
situations of a transition instances of `Γ` of their indices: the same instance unless the
transition is a crossing, which then follows a link between them. Then the two situations denote
one subterm, or neither denotes one.
* A descent or an ascent moves a letter between the place and the stack, and keeps the address
  `ωω'`.
* A crossing follows a link, whose two arguments `θ` makes equal.
* A switch stays in one instance `γ` and moves between two places of one variable `y_γ`, so both
  situations denote the subterm at `ω'` of `y_γ[θ]`. -/
theorem Transition.denote_eq (hθ : Solves (Γ.equations P) θ) {x y : Situation ι} {γ γ' : Nat}
    (h : Transition P R x y) (hx : Γ.instances[γ]? = some x.state.index)
    (hy : Γ.instances[γ']? = some y.state.index) (hv : ¬ IsCrossing x y → γ' = γ)
    (hl : IsCrossing x y → Γ.Linked ⟨γ, x.state.pos⟩ ⟨γ', y.state.pos⟩) :
    denote P θ γ' y = denote P θ γ x := by
  cases h with
  | descent =>
    rw [hv fun hc => nomatch hc.1]
    simp only [denote, List.reverse_cons, List.append_assoc, List.singleton_append]
  | ascent =>
    rw [hv fun hc => nomatch hc.2]
    simp only [denote, List.reverse_cons, List.append_assoc, List.singleton_append]
  | @crossing j j' p p' β a a' ha ha' _ _ =>
    have h₁ : Γ.argument P ⟨γ, p⟩ = some (a.arg.rename (slot γ)) := argument_of_literalAt hx ha
    have h₂ : Γ.argument P ⟨γ', p'⟩ = some (a'.arg.rename (slot γ')) :=
      argument_of_literalAt hy ha'
    have heq : (a.arg.rename (slot γ)).subst θ = (a'.arg.rename (slot γ')).subst θ := by
      rcases hl ⟨rfl, rfl⟩ with hm | hm
      · exact Interaction.solves_equations_iff.mp hθ _ hm _ _ h₁ h₂
      · exact (Interaction.solves_equations_iff.mp hθ _ hm _ _ h₂ h₁).symm
    simp only [denote, argAt_of_literalAt ha, argAt_of_literalAt ha', heq]
  | switch _ _ _ hy₁ hy₂ =>
    rw [hv fun hc => nomatch hc.1]
    simp only [denote, subtermAt_append, subtermAt_rename_subst _ _ hy₁,
      subtermAt_rename_subst _ _ hy₂]

/-- **Lemma 7.7(1)** ("Address pumping", RES-077): in a run realised by `Γ`, under a unifier `θ` of
the equations of `Γ`, all the situations denote one subterm, or none denotes one. The paper takes a
matching and a ground unifier; neither is needed. -/
theorem Realises.denote_eq {s : Nat → Situation ι} {n : Nat} {γ : Nat → Nat}
    (hs : IsRun P R s n) (hΓ : Realises Γ s n γ) (hθ : Solves (Γ.equations P) θ) :
    ∀ i ≤ n, denote P θ (γ i) (s i) = denote P θ (γ 0) (s 0)
  | 0, _ => rfl
  | i + 1, hi => by
    rw [(hs.2 i (by omega)).denote_eq hθ (hΓ.index i (by omega)) (hΓ.index (i + 1) hi)
      (hΓ.visit i (by omega)) (hΓ.link i (by omega))]
    exact Realises.denote_eq hs hΓ hθ i (by omega)

end Denotation

/-! ## The states are at most `2|P|` -/

section States

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [Fintype ι]

open scoped Classical in
/-- **The states** of the address automaton of a finite programme `P` on `R` (Definition 7.6): the
places `(r, ω)`, each with the two directions. -/
noncomputable def states : Finset (State ι) :=
  Finset.univ.biUnion fun j => (positionsOnR P R j).biUnion fun p =>
    (addresses (argAt P j p)).toFinset.biUnion fun ω => {⟨j, p, ω, .down⟩, ⟨j, p, ω, .up⟩}

variable {P R}

open scoped Classical in
/-- Every state at a place is one of the `states`. -/
theorem mem_states {x : State ι} (h : x.AtPlace P R) : x ∈ states P R := by
  obtain ⟨hp, u, hu⟩ := h
  simp only [states, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨x.index, x.pos, mem_positionsOnR.mpr hp, x.addr, mem_addresses.mpr ⟨u, hu⟩, ?_⟩
  cases x with
  | mk j p ω d => cases d <;> simp

open scoped Classical in
/-- **A finite programme has at most `2|P|` states** (Definition 7.6): two for each place, and the
places of a position are the addresses of its argument, as many as its nodes. -/
theorem card_states_le : (states P R).card ≤ 2 * sizeOnR P R := by
  have key : ∀ j p, ((addresses (argAt P j p)).toFinset.biUnion fun ω =>
      ({⟨j, p, ω, .down⟩, ⟨j, p, ω, .up⟩} : Finset (State ι))).card ≤
        nodes (argAt P j p) + nodes (argAt P j p) := by
    intro j p
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ ω ∈ (addresses (argAt P j p)).toFinset,
          ({⟨j, p, ω, .down⟩, ⟨j, p, ω, .up⟩} : Finset (State ι)).card
        ≤ ∑ _ω ∈ (addresses (argAt P j p)).toFinset, 2 :=
          Finset.sum_le_sum fun _ _ => Finset.card_le_two
      _ = (addresses (argAt P j p)).toFinset.card * 2 := Finset.sum_const_nat fun _ _ => rfl
      _ ≤ nodes (argAt P j p) * 2 :=
          Nat.mul_le_mul_right 2 ((List.toFinset_card_le _).trans (length_addresses _).le)
      _ = nodes (argAt P j p) + nodes (argAt P j p) := by omega
  calc (states P R).card
      ≤ ∑ j, ∑ p ∈ positionsOnR P R j, (nodes (argAt P j p) + nodes (argAt P j p)) := by
        unfold states
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
        exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => key j p)
    _ = 2 * sizeOnR P R := by
        simp only [Finset.sum_add_distrib, sizeOnR]
        omega

end States

end AddressAutomaton

end Matchings
end Contraction
