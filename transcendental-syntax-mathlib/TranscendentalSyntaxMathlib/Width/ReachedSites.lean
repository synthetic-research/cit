import TranscendentalSyntaxMathlib.Width.AddressPumping
import TranscendentalSyntaxMathlib.Width.PrunedUnifiers

/-!
# Reached sites

The address pumping behind rows 2 and 4 of Theorem 7.12, "Decidable fragments" (RES-082), of
Paper IV (Resources) at main 67ceca11 (Appendix A.6, "Linear arguments and one-sided sharing"):
if no transition of the address automaton of a finite programme is an internal switch, then (H)
implies `H_{2|P|}` (`satisfiesHeight_of_noInternalSwitch`). Rows 2 and 4 themselves are in
`Width/LinearArguments.lean`.

* **Realised paths** (`RealisedStep`, `RealisedPath`): transitions of the automaton between
  situations given instances of a matching `Γ`, as in `Realises`. The second situation is given
  an instance of the index of its position; a transition that is not a crossing keeps the
  instance, and a crossing follows a link. A realised path starts at a labelled start
  (`IsStart`): a place on `R` that is not a variable, at a state `↑`, with the empty stack.
* **Reached sites** (`siteAddr`, `ReachedFrom`, `ReachedSite`): a situation given the instance
  `γ`, at the position `r`, stands for the site `((γ, r), ω)` whose address `ω` is made of its
  place and its stack. A site is reached from a situation when a realised path from it leads to a
  situation that stands for the site, and reached when it is reached from a labelled start.
* **Closure** (`exists_isStart_of_labelled`, `reachedSite_of_labelled`, `ReachedFrom.of_linked`,
  `ReachedFrom.of_varPlaceOn`, `ReachedSite.of_linked`, `ReachedSite.of_varPlaceOn`): the reached
  sites contain the labelled sites of the arguments on `R`, and the sites reached from a start
  pass along the paper's link moves and sharing moves. So `exists_ground_unifier_of_closed`
  applies to the reached sites, and Lemma A.30 (`Width/SitePaths.lean`) to the sites reached from
  one start.
* **Depth** (`ReachedSite.exists_run`): a reached site of depth `k` gives a run of the automaton
  from the empty stack to a stack of `k` letters. Without internal switches, Lemma 7.7(3)
  (`IsRun.not_satisfiesH`) then bounds `k` under (H): `k < 2|P|`. The run starts at a state `↑`,
  and `Γ` realises it with the instances of the path (`ReachedSite.exists_realisedRun`,
  `RealisedPath.exists_realises`), as `Width/PartnerSetPumping.lean` uses.

**The route.** The paper's proof of row 4 takes the sites at which a label is forced: those that
a path of the site graph joins to a labelled site. Lemma A.30, "Paths and runs", reads a shortest
such path as a run, Lemma 7.7(3) bounds the depths of these sites, and Lemma A.29, "Forced
labels", builds a ground unifier from the forced labels. Here the reached sites take the place of
the forced sites, and `Width/PrunedUnifiers.lean` the place of Lemma A.29; the two lemmas
themselves are in `Width/ForcedLabels.lean` and `Width/SitePaths.lean`. Realised paths only go
forward, so the closure under the moves records where a situation comes from:
* a situation at a state `↓` follows, through descents that keep its site, a crossing from the
  root, at a state `↑`, of the occurrence linked to its own (`RealisedPath.down_cases`). As links
  are disjoint, a link move from it goes back there;
* a situation at a state `↑` is on the first ascent from the start, or follows, through ascents
  that keep its site, a switch from a place of the variable whose place it ascends from
  (`RealisedPath.up_cases`). A sharing move from it is then one switch away.

**Addresses** are read from the place up to the root, as in `Width/Rounds.lean`: the site of a
situation `((r, ω, ·), ω')` has the address `ω'.reverse ++ ω`, as for `denote`.

Uses, from the core: `Interaction` with `instances`, `literal` and `Linked`,
`Interaction.Linked.eq_of_linked`, `Literal.Complementary.symm`, `slot_injective`. From this
package: `Width/AddressAutomaton.lean` (`Transition`, `IsRun`, `Realises`, `PlaceOn`,
`State.AtPlace`, `IsCrossing`, `IsInternalSwitch`, `Transition.atPlace_right`, `subtermAt_append`,
`eq_nil_of_subtermAt_eq_some`), `Width/AddressPumping.lean` (`IsRun.not_satisfiesH`),
`Width/PrunedUnifiers.lean` (`VarPlaceOn`, `exists_ground_unifier_of_closed`),
`Width/Rounds.lean` (`subtermAt`, `subtermAt_cons_eq_some`), `Width/TreeCoverings.lean`
(`subtermAt_rename`, `rename_eq_var`), `Width/RouteFlows.lean` (`literalAt`, `PositionOn`,
`literal_eq_literalAt`, `exists_of_literal_eq_some`), `Width/CycleRankOne.lean`
(`argAt_of_literalAt`, `sizeOnR`) and `Width/Matchings.lean` (`IsMatching`, `SatisfiesH`,
`SatisfiesHeight`). From Mathlib: `Relation.ReflTransGen`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Addresses above a place of a variable -/

section Leaves

/-- **Addresses above a place of a variable**: if `κ ++ ω` is also `κ' ++ ω'`, for a place `ω` of a
variable and an address `ω'` of the same term, then `ω'` lies above `ω`: `ω = β ++ ω'` and
`κ' = κ ++ β` for some `β`. A variable has no subterm below its place. -/
theorem exists_eq_append_of_var {t u : Term Symbol} {ω ω' κ κ' : Address} {y : Nat}
    (hω : subtermAt t ω = some (.var y)) (hω' : subtermAt t ω' = some u)
    (h : κ ++ ω = κ' ++ ω') : ∃ β, ω = β ++ ω' ∧ κ' = κ ++ β := by
  rcases List.append_eq_append_iff.mp h with ⟨as, h₁, h₂⟩ | ⟨bs, h₁, h₂⟩
  · exact ⟨as, h₂, h₁⟩
  · rw [h₂, subtermAt_append, hω] at hω'
    change subtermAt (Term.var y) bs = some u at hω'
    have hbs : bs = [] := eq_nil_of_subtermAt_eq_some rfl hω'
    subst hbs
    exact ⟨[], by simpa using h₂.symm, by simpa using h₁.symm⟩

/-- **Two places of variables at one address**: if `κ ++ ω` is also `κ' ++ ω'`, for two places `ω`
and `ω'` of variables in one term, then `ω = ω'` and `κ = κ'`. -/
theorem eq_of_var_of_var {t : Term Symbol} {ω ω' κ κ' : Address} {y y' : Nat}
    (hω : subtermAt t ω = some (.var y)) (hω' : subtermAt t ω' = some (.var y'))
    (h : κ ++ ω = κ' ++ ω') : ω = ω' ∧ κ = κ' := by
  obtain ⟨β, h₁, h₂⟩ := exists_eq_append_of_var hω hω' h
  rw [h₁, subtermAt_append, hω'] at hω
  change subtermAt (Term.var y') β = some (.var y) at hω
  have hβ : β = [] := eq_nil_of_subtermAt_eq_some rfl hω
  subst hβ
  exact ⟨by simpa using h₁, by simpa using h₂.symm⟩

end Leaves

namespace AddressAutomaton

/-! ## Realised paths and reached sites -/

section Definitions

variable (P : ι → Clause Symbol) (R : Symbol → Prop) (Γ : TranscendentalSyntax.Interaction ι)

/-- **A transition realised by `Γ`** between two situations given instances of `Γ` (Section 7.3,
after Definition 7.6, as in `Realises`): a transition of the automaton of `P` on `R`, the second
situation given an instance of the index of its position, the same instance unless the
transition is a crossing, and then one linked to the first. -/
def RealisedStep (c c' : Nat × Situation ι) : Prop :=
  Transition P R c.2 c'.2 ∧ Γ.instances[c'.1]? = some c'.2.state.index ∧
    (¬ IsCrossing c.2 c'.2 → c'.1 = c.1) ∧
    (IsCrossing c.2 c'.2 → Γ.Linked ⟨c.1, c.2.state.pos⟩ ⟨c'.1, c'.2.state.pos⟩)

/-- **A realised path** from `c` to `c'`: a sequence of transitions realised by `Γ`. -/
abbrev RealisedPath (c c' : Nat × Situation ι) : Prop :=
  Relation.ReflTransGen (RealisedStep P R Γ) c c'

/-- **A labelled start**: the situation `((r, ω, ↑), Λ)` at a place `(r, ω)` on `R` whose subterm
is not a variable, given an instance of `Γ` of the index of `r`. -/
def IsStart (c : Nat × Situation ι) : Prop :=
  Γ.instances[c.1]? = some c.2.state.index ∧ c.2.state.dir = .up ∧ c.2.stack = [] ∧
    PositionOn P R c.2.state.index c.2.state.pos ∧
    ∃ u, subtermAt (argAt P c.2.state.index c.2.state.pos) c.2.state.addr = some u ∧
      ∀ y, u ≠ .var y

/-- **A reached site** `(o, ω)` of `Γ`: a realised path from a labelled start leads to a situation
given the instance of `o`, at the position of `o`, whose place and stack make up the address
`ω`. -/
def ReachedSite (o : Occurrence) (ω : Address) : Prop :=
  ∃ c₀ j α d ξ, IsStart P R Γ c₀ ∧
    RealisedPath P R Γ c₀ (o.inst, ⟨⟨j, o.pos, α, d⟩, ξ⟩) ∧ ξ.reverse ++ α = ω

/-- **A site `(o, ω)` reached from `c₀`**: a realised path from `c₀` leads to a situation, given
the instance of `o`, at the position of `o`, whose place and stack make up the address `ω`. A
reached site is one reached from a labelled start. -/
def ReachedFrom (c₀ : Nat × Situation ι) (o : Occurrence) (ω : Address) : Prop :=
  ∃ j α d ξ, RealisedPath P R Γ c₀ (o.inst, ⟨⟨j, o.pos, α, d⟩, ξ⟩) ∧ ξ.reverse ++ α = ω

end Definitions

/-- **The address of the site of a situation**: its place, below it its stack, read from the place
down, as `denote` reads them. -/
def siteAddr (x : Situation ι) : Address := x.stack.reverse ++ x.state.addr

/-! ## Where a situation comes from -/

section Origins

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}
  {c₀ : Nat × Situation ι}

/-- Along a realised path from a start, each situation is given an instance of the index of its
position, and lies at a place. -/
theorem RealisedPath.inv (h₀ : IsStart P R Γ c₀) {c : Nat × Situation ι}
    (h : RealisedPath P R Γ c₀ c) :
    Γ.instances[c.1]? = some c.2.state.index ∧ c.2.state.AtPlace P R := by
  induction h with
  | refl =>
    obtain ⟨hi, -, -, hp, u, hu, -⟩ := h₀
    exact ⟨hi, hp, u, hu⟩
  | tail _ hs _ => exact ⟨hs.2.1, hs.1.atPlace_right⟩

/-- **Where a state `↓` comes from**: on a realised path from a start, a situation at a state `↓`
follows, through descents that keep its site, a crossing from the root, at a state `↑`, of an
occurrence linked to its own, with the stack that makes up its site. -/
theorem RealisedPath.down_cases (h₀ : IsStart P R Γ c₀) :
    ∀ {c : Nat × Situation ι}, RealisedPath P R Γ c₀ c → c.2.state.dir = .down →
      ∃ (o : Occurrence) (j : ι), Γ.Linked o ⟨c.1, c.2.state.pos⟩ ∧
        RealisedPath P R Γ c₀ (o.inst, ⟨⟨j, o.pos, [], .up⟩, (siteAddr c.2).reverse⟩) := by
  intro c h
  induction h with
  | refl =>
    intro hd
    exact nomatch h₀.2.1.symm.trans hd
  | @tail b c hb hs ih =>
    intro hd
    obtain ⟨γb, xb⟩ := b
    obtain ⟨γc, xc⟩ := c
    obtain ⟨ht, -, hv, hl⟩ := hs
    have ht' : Transition P R xb xc := ht
    cases ht' with
    | descent =>
      have hγ : γc = γb := hv fun hc => nomatch hc.1
      subst hγ
      obtain ⟨o, j', ho, hr⟩ := ih rfl
      exact ⟨o, j', ho, by simpa [siteAddr] using hr⟩
    | ascent => exact nomatch hd
    | @crossing j _ p _ _ _ _ _ _ _ _ =>
      refine ⟨⟨γb, p⟩, j, hl ⟨rfl, rfl⟩, ?_⟩
      simpa [siteAddr] using hb
    | switch => exact nomatch hd

/-- **Where a state `↑` comes from**: on a realised path from a start, a situation at a state `↑`
is on the first ascent, with the site of the start, or it follows, through ascents that keep its
site, a switch from a place `(p, ω₁)` of a variable `y` to a place `ω₂` of `y` in its own
argument. -/
theorem RealisedPath.up_cases (h₀ : IsStart P R Γ c₀) :
    ∀ {c : Nat × Situation ι}, RealisedPath P R Γ c₀ c → c.2.state.dir = .up →
      (c.1 = c₀.1 ∧ c.2.state.index = c₀.2.state.index ∧ c.2.state.pos = c₀.2.state.pos ∧
        siteAddr c.2 = c₀.2.state.addr) ∨
      ∃ p ω₁ ω₂ ζ y, RealisedPath P R Γ c₀ (c.1, ⟨⟨c.2.state.index, p, ω₁, .down⟩, ζ⟩) ∧
        subtermAt (argAt P c.2.state.index p) ω₁ = some (.var y) ∧
        subtermAt (argAt P c.2.state.index c.2.state.pos) ω₂ = some (.var y) ∧
        (p, ω₁) ≠ (c.2.state.pos, ω₂) ∧ siteAddr c.2 = ζ.reverse ++ ω₂ := by
  intro c h
  induction h with
  | refl =>
    intro _
    refine Or.inl ⟨rfl, rfl, rfl, ?_⟩
    simp [siteAddr, h₀.2.2.1]
  | @tail b c hb hs ih =>
    intro hd
    obtain ⟨γb, xb⟩ := b
    obtain ⟨γc, xc⟩ := c
    obtain ⟨ht, -, hv, -⟩ := hs
    have ht' : Transition P R xb xc := ht
    cases ht' with
    | descent => exact nomatch hd
    | crossing => exact nomatch hd
    | ascent =>
      have hγ : γc = γb := hv fun hc => nomatch hc.2
      subst hγ
      rcases ih rfl with ⟨h₁, h₂, h₃, h₄⟩ | ⟨p', ω₁, ω₂, ζ, y, hr, hy₁, hy₂, hne, hsite⟩
      · refine Or.inl ⟨h₁, h₂, h₃, ?_⟩
        rw [← h₄]
        simp [siteAddr]
      · refine Or.inr ⟨p', ω₁, ω₂, ζ, y, hr, hy₁, hy₂, hne, ?_⟩
        rw [← hsite]
        simp [siteAddr]
    | @switch _ p _ ω ω' β y _ _ hne hy hy' =>
      have hγ : γc = γb := hv fun hc => nomatch hc.1
      subst hγ
      exact Or.inr ⟨p, ω, ω', β, y, hb, hy, hy', hne, rfl⟩

/-- **Ascending to the root** along a realised path: from a situation at a state `↑`, at a place
`α` of its argument, ascents lead to the root, pushing `α` onto the stack. -/
theorem RealisedPath.ascend {γ : Nat} {j : ι} {p : Nat} (hγ : Γ.instances[γ]? = some j) :
    ∀ (α : Address) {ξ : Address}, PlaceOn P R j p α →
      RealisedPath P R Γ c₀ (γ, ⟨⟨j, p, α, .up⟩, ξ⟩) →
      RealisedPath P R Γ c₀ (γ, ⟨⟨j, p, [], .up⟩, α.reverse ++ ξ⟩)
  | [], _, _, h => by simpa using h
  | b :: α, ξ, hpl, h => by
    have hstep : RealisedStep P R Γ (γ, ⟨⟨j, p, b :: α, .up⟩, ξ⟩) (γ, ⟨⟨j, p, α, .up⟩, b :: ξ⟩) :=
      ⟨.ascent hpl, hγ, fun _ => rfl, fun hc => nomatch hc.2⟩
    have hpl' : PlaceOn P R j p α := by
      obtain ⟨hp, u, hu⟩ := hpl
      obtain ⟨l, r, hl, -⟩ := subtermAt_cons_eq_some.mp hu
      exact ⟨hp, _, hl⟩
    have h' := RealisedPath.ascend hγ α hpl' (Relation.ReflTransGen.tail h hstep)
    simpa [List.reverse_cons, List.append_assoc] using h'

/-- **Descending to a place** along a realised path: from a situation at a state `↓`, at the
address `α` of its argument, descents lead to the address `κ.reverse ++ α`, popping `κ` from the
stack, when the argument has a subterm there. -/
theorem RealisedPath.descend {γ : Nat} {j : ι} {p : Nat} {ξ : Address} {u : Term Symbol}
    (hγ : Γ.instances[γ]? = some j) (hp : PositionOn P R j p) :
    ∀ (κ : Address) {α : Address}, subtermAt (argAt P j p) (κ.reverse ++ α) = some u →
      RealisedPath P R Γ c₀ (γ, ⟨⟨j, p, α, .down⟩, κ ++ ξ⟩) →
      RealisedPath P R Γ c₀ (γ, ⟨⟨j, p, κ.reverse ++ α, .down⟩, ξ⟩)
  | [], _, _, h => by simpa using h
  | b :: κ, α, hu, h => by
    have hu' : subtermAt (argAt P j p) (κ.reverse ++ b :: α) = some u := by
      simpa [List.reverse_cons, List.append_assoc] using hu
    have hv : ∃ v, subtermAt (argAt P j p) (b :: α) = some v := by
      rw [subtermAt_append] at hu'
      obtain ⟨v, hv, -⟩ := Option.bind_eq_some_iff.mp hu'
      exact ⟨v, hv⟩
    obtain ⟨v, hv⟩ := hv
    obtain ⟨l, r, hα, -⟩ := subtermAt_cons_eq_some.mp hv
    have hstep : RealisedStep P R Γ (γ, ⟨⟨j, p, α, .down⟩, b :: (κ ++ ξ)⟩)
        (γ, ⟨⟨j, p, b :: α, .down⟩, κ ++ ξ⟩) :=
      ⟨.descent hp hα, hγ, fun _ => rfl, fun hc => nomatch hc.1⟩
    have h' := RealisedPath.descend hγ hp κ hu' (Relation.ReflTransGen.tail h hstep)
    simpa [List.reverse_cons, List.append_assoc] using h'

/-- **A realised path is a realised run** (Section 7.3, after Definition 7.6): a realised path from
a labelled start is a run that `Γ` realises, its first and last situations given the instances of
the ends of the path. -/
theorem RealisedPath.exists_realises (h₀ : IsStart P R Γ c₀) {c : Nat × Situation ι}
    (h : RealisedPath P R Γ c₀ c) :
    ∃ s n γ, IsRun P R s n ∧ Realises Γ s n γ ∧ s 0 = c₀.2 ∧ γ 0 = c₀.1 ∧ s n = c.2 ∧
      γ n = c.1 := by
  induction h with
  | refl =>
    obtain ⟨hi, -, -, hp, u, hu, -⟩ := h₀
    exact ⟨fun _ => c₀.2, 0, fun _ => c₀.1,
      ⟨⟨hp, u, hu⟩, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
      ⟨fun _ _ => hi, fun i hi => absurd hi (Nat.not_lt_zero i),
        fun i hi => absurd hi (Nat.not_lt_zero i)⟩, rfl, rfl, rfl, rfl⟩
  | @tail b c _ hs ih =>
    obtain ⟨s, n, γ, hrun, hreal, h0, hγ0, hn, hγn⟩ := ih
    obtain ⟨ht, hi, hv, hl⟩ := hs
    refine ⟨fun i => if i ≤ n then s i else c.2, n + 1, fun i => if i ≤ n then γ i else c.1,
      ⟨by simpa using hrun.1, fun i hi' => ?_⟩,
      ⟨fun i hi' => ?_, fun i hi' hc => ?_, fun i hi' hc => ?_⟩, by simp [h0], by simp [hγ0],
      by simp only [show ¬ (n + 1 ≤ n) by omega, ↓reduceIte],
      by simp only [show ¬ (n + 1 ≤ n) by omega, ↓reduceIte]⟩
    · by_cases hin : i < n
      · simp only [show i ≤ n by omega, show i + 1 ≤ n by omega, ↓reduceIte]
        exact hrun.2 i hin
      · have hi'' : i = n := by omega
        rw [hi'']
        simp only [le_refl, ↓reduceIte, show ¬ (n + 1 ≤ n) by omega]
        rw [hn]
        exact ht
    · by_cases hin : i ≤ n
      · simp only [hin, ↓reduceIte]
        exact hreal.index i hin
      · simp only [hin, ↓reduceIte]
        exact hi
    · by_cases hin : i < n
      · simp only [show i ≤ n by omega, show i + 1 ≤ n by omega, ↓reduceIte] at hc ⊢
        exact hreal.visit i hin hc
      · have hi'' : i = n := by omega
        rw [hi''] at hc ⊢
        simp only [le_refl, ↓reduceIte, show ¬ (n + 1 ≤ n) by omega] at hc ⊢
        rw [hn] at hc
        rw [hγn]
        exact hv hc
    · by_cases hin : i < n
      · simp only [show i ≤ n by omega, show i + 1 ≤ n by omega, ↓reduceIte] at hc ⊢
        exact hreal.link i hin hc
      · have hi'' : i = n := by omega
        rw [hi''] at hc ⊢
        simp only [le_refl, ↓reduceIte, show ¬ (n + 1 ≤ n) by omega] at hc ⊢
        rw [hn] at hc
        rw [hn, hγn]
        exact hl hc

/-- **A realised path is a run**: forgetting the instances, a realised path from a start is a run
of the automaton, with the same first and last situations. -/
theorem RealisedPath.exists_run (h₀ : IsStart P R Γ c₀) {c : Nat × Situation ι}
    (h : RealisedPath P R Γ c₀ c) : ∃ s n, IsRun P R s n ∧ s 0 = c₀.2 ∧ s n = c.2 :=
  let ⟨s, n, _, hrun, _, h0, _, hn, _⟩ := RealisedPath.exists_realises h₀ h
  ⟨s, n, hrun, h0, hn⟩

end Origins

/-! ## The closure of the reached sites -/

section Closure

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}
  {c₀ : Nat × Situation ι}

/-- **The start at a labelled place**: a place of an argument on `R` whose subterm is not a
variable is a labelled start, given its instance. -/
theorem exists_isStart_of_labelled {o : Occurrence} {a : Literal Symbol} {ω : Address}
    {u : Term Symbol} (ho : Γ.literal P o = some a) (hR : R a.symbol)
    (hu : subtermAt (a.arg.rename (slot o.inst)) ω = some u) (hv : ∀ x, u ≠ .var x) :
    ∃ j, IsStart P R Γ (o.inst, ⟨⟨j, o.pos, ω, .up⟩, []⟩) := by
  obtain ⟨j, hj, hja⟩ := exists_of_literal_eq_some ho
  rw [subtermAt_rename] at hu
  obtain ⟨u₀, hu₀, rfl⟩ := Option.map_eq_some_iff.mp hu
  have hv₀ : ∀ y, u₀ ≠ .var y := fun y h => hv (slot o.inst y) (by subst h; rfl)
  refine ⟨j, hj, rfl, rfl, ⟨a, hja, hR⟩, u₀, ?_, hv₀⟩
  show subtermAt (argAt P j o.pos) ω = some u₀
  rw [argAt_of_literalAt hja]
  exact hu₀

/-- **Labelled sites are reached**: the start at a labelled place of an argument on `R` reaches its
own site. -/
theorem reachedSite_of_labelled {o : Occurrence} {a : Literal Symbol} {ω : Address}
    {u : Term Symbol} (ho : Γ.literal P o = some a) (hR : R a.symbol)
    (hu : subtermAt (a.arg.rename (slot o.inst)) ω = some u) (hv : ∀ x, u ≠ .var x) :
    ReachedSite P R Γ o ω :=
  let ⟨j, hs⟩ := exists_isStart_of_labelled ho hR hu hv
  ⟨_, j, ω, .up, [], hs, Relation.ReflTransGen.refl, by simp⟩

/-- **Sites reached from a start pass along links** (the paper's link moves): a link move from a
site reached at a state `↑` is a crossing; from one reached at a state `↓`, it goes back to the
root from which the site was entered, the link being unique. -/
theorem ReachedFrom.of_linked (hΓ : IsMatching P R Γ) (h₀ : IsStart P R Γ c₀) {o o' : Occurrence}
    {ω : Address} (h : ReachedFrom P R Γ c₀ o ω) (hl : Γ.Linked o o') :
    ReachedFrom P R Γ c₀ o' ω := by
  obtain ⟨j, α, d, ξ, hr, rfl⟩ := h
  obtain ⟨hj, hpl⟩ := RealisedPath.inv h₀ hr
  change Γ.instances[o.inst]? = some j at hj
  have hpl' : PlaceOn P R j o.pos α := hpl
  cases d with
  | up =>
    have hpart : ∃ a b, Γ.literal P o = some a ∧ Γ.literal P o' = some b ∧ R a.symbol ∧
        a.Complementary b := by
      rcases hl with hl | hl
      · exact hΓ.partners _ hl
      · obtain ⟨a, b, ha, hb, hR, hc⟩ := hΓ.partners _ hl
        exact ⟨b, a, hb, ha, hc.2.1 ▸ hR, hc.symm⟩
    obtain ⟨a, b, ha, hb, hR, hc⟩ := hpart
    obtain ⟨j', hj', hb'⟩ := exists_of_literal_eq_some hb
    have ha' : literalAt P j o.pos = some a := by
      rw [← literal_eq_literalAt hj]
      exact ha
    have hroot := RealisedPath.ascend hj α hpl' hr
    have hstep : RealisedStep P R Γ (o.inst, ⟨⟨j, o.pos, [], .up⟩, α.reverse ++ ξ⟩)
        (o'.inst, ⟨⟨j', o'.pos, [], .down⟩, α.reverse ++ ξ⟩) :=
      ⟨.crossing ha' hb' hR hc, hj', fun hnc => (hnc ⟨rfl, rfl⟩).elim, fun _ => hl⟩
    exact ⟨j', [], .down, α.reverse ++ ξ, Relation.ReflTransGen.tail hroot hstep, by simp⟩
  | down =>
    obtain ⟨o'', j'', hl'', hr''⟩ := RealisedPath.down_cases h₀ hr rfl
    have he : o' = o'' := Interaction.Linked.eq_of_linked hΓ.disjoint hl hl''.symm
    subst he
    exact ⟨j'', [], .up, _, hr'', by simp [siteAddr]⟩

/-- **Reached sites pass along links** (the paper's link moves), from the same start. -/
theorem ReachedSite.of_linked (hΓ : IsMatching P R Γ) {o o' : Occurrence} {ω : Address}
    (h : ReachedSite P R Γ o ω) (hl : Γ.Linked o o') : ReachedSite P R Γ o' ω :=
  let ⟨c₀, j, α, d, ξ, h₀, hr, hω⟩ := h
  let ⟨j', α', d', ξ', hr', hω'⟩ := ReachedFrom.of_linked hΓ h₀ ⟨j, α, d, ξ, hr, hω⟩ hl
  ⟨c₀, j', α', d', ξ', h₀, hr', hω'⟩

/-- **Sites reached from a start pass between two places of one variable** (the paper's sharing
moves): from a site reached at a state `↓`, descend to the place of the variable and switch; from
one reached at a state `↑`, switch from the place that the site was entered from. -/
theorem ReachedFrom.of_varPlaceOn (h₀ : IsStart P R Γ c₀) {x : Nat} {s s' : Occurrence × Address}
    {ζ : Address} (h : ReachedFrom P R Γ c₀ s.1 (ζ ++ s.2)) (hs : VarPlaceOn P R Γ x s)
    (hs' : VarPlaceOn P R Γ x s') : ReachedFrom P R Γ c₀ s'.1 (ζ ++ s'.2) := by
  obtain ⟨⟨γ, q⟩, ω⟩ := s
  obtain ⟨⟨γ', q'⟩, ω'⟩ := s'
  obtain ⟨a, ha, hR, hx⟩ := hs
  obtain ⟨a', ha', hR', hx'⟩ := hs'
  change subtermAt (a.arg.rename (slot γ)) ω = some (.var x) at hx
  change subtermAt (a'.arg.rename (slot γ')) ω' = some (.var x) at hx'
  -- the variable, before the renaming by the instance
  have hvar : ∀ {γ₁ : Nat} {t : Term Symbol} {ω₁ : Address},
      subtermAt (t.rename (slot γ₁)) ω₁ = some (.var x) →
        ∃ y, subtermAt t ω₁ = some (.var y) ∧ x = slot γ₁ y := by
    intro γ₁ t ω₁ hx₁
    rw [subtermAt_rename] at hx₁
    obtain ⟨u, hu, hu'⟩ := Option.map_eq_some_iff.mp hx₁
    obtain ⟨y, rfl, rfl⟩ := rename_eq_var.mp hu'
    exact ⟨y, hu, rfl⟩
  obtain ⟨y, hy, rfl⟩ := hvar hx
  obtain ⟨y', hy', hyy⟩ := hvar hx'
  obtain ⟨hγ, hyy'⟩ := slot_injective hyy
  cases hγ
  cases hyy'
  -- one index, and the two places as places of the arguments of `P`
  obtain ⟨j, hj, hja⟩ := exists_of_literal_eq_some ha
  obtain ⟨j', hj', hja'⟩ := exists_of_literal_eq_some ha'
  change Γ.instances[γ]? = some j at hj
  change Γ.instances[γ]? = some j' at hj'
  change literalAt P j q = some a at hja
  change literalAt P j' q' = some a' at hja'
  have hjj : j = j' := Option.some.inj (hj.symm.trans hj')
  cases hjj
  have hp : PositionOn P R j q := ⟨a, hja, hR⟩
  have hp' : PositionOn P R j q' := ⟨a', hja', hR'⟩
  rw [← argAt_of_literalAt hja] at hy
  rw [← argAt_of_literalAt hja'] at hy'
  -- the reached situation
  show ReachedFrom P R Γ c₀ ⟨γ, q'⟩ (ζ ++ ω')
  obtain ⟨jc, α, d, ξ, hr, hω⟩ := h
  change RealisedPath P R Γ c₀ (γ, ⟨⟨jc, q, α, d⟩, ξ⟩) at hr
  change ξ.reverse ++ α = ζ ++ ω at hω
  obtain ⟨hjc, hpl⟩ := RealisedPath.inv h₀ hr
  change Γ.instances[γ]? = some jc at hjc
  have hjj : j = jc := Option.some.inj (hj.symm.trans hjc)
  cases hjj
  have hpl' : PlaceOn P R j q α := hpl
  cases d with
  | down =>
    obtain ⟨-, u, hu⟩ := hpl'
    obtain ⟨β, hβ, hξ⟩ := exists_eq_append_of_var hy hu hω.symm
    have hξ' : ξ = β.reverse ++ ζ.reverse := by
      have h' := congrArg List.reverse hξ
      simpa using h'
    have hu' : subtermAt (argAt P j q) (β.reverse.reverse ++ α) = some (.var y) := by
      rw [List.reverse_reverse, ← hβ]
      exact hy
    have hpath : RealisedPath P R Γ c₀ (γ, ⟨⟨j, q, α, .down⟩, β.reverse ++ ζ.reverse⟩) := by
      rw [← hξ']
      exact hr
    have hd := RealisedPath.descend hj hp β.reverse hu' hpath
    rw [List.reverse_reverse, ← hβ] at hd
    by_cases hne : (q, ω) = (q', ω')
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj hne
      cases h₁
      cases h₂
      exact ⟨j, α, .down, ξ, hr, hω⟩
    · have hstep : RealisedStep P R Γ (γ, ⟨⟨j, q, ω, .down⟩, ζ.reverse⟩)
          (γ, ⟨⟨j, q', ω', .up⟩, ζ.reverse⟩) :=
        ⟨.switch hp hp' hne hy hy', hj, fun _ => rfl, fun hc => nomatch hc.1⟩
      exact ⟨j, ω', .up, ζ.reverse, Relation.ReflTransGen.tail hd hstep, by simp⟩
  | up =>
    rcases RealisedPath.up_cases h₀ hr rfl with
      ⟨-, h₂, h₃, h₄⟩ | ⟨p'', ω₁, ω₂, ζ', y'', hr'', hy₁, hy₂, -, hsite⟩
    · -- on the first ascent: the start would be the place of a variable, or below it
      obtain ⟨-, -, -, -, u₀, hu₀, hv₀⟩ := h₀
      change j = c₀.2.state.index at h₂
      change q = c₀.2.state.pos at h₃
      change ξ.reverse ++ α = c₀.2.state.addr at h₄
      rw [← h₂, ← h₃, ← h₄, hω, subtermAt_append, hy] at hu₀
      change subtermAt (Term.var y) ζ = some u₀ at hu₀
      have hζ : ζ = [] := eq_nil_of_subtermAt_eq_some rfl hu₀
      subst hζ
      exact absurd (Option.some.inj hu₀).symm (hv₀ y)
    · -- after a switch from `(p'', ω₁)` to the place `ω₂`, which is the place `ω`
      change subtermAt (argAt P j q) ω₂ = some (.var y'') at hy₂
      change ξ.reverse ++ α = ζ'.reverse ++ ω₂ at hsite
      obtain ⟨hω₂, hζ'⟩ := eq_of_var_of_var hy hy₂ (hω.symm.trans hsite)
      cases hω₂
      have hyy : y = y'' := Term.var.inj (Option.some.inj (hy.symm.trans hy₂))
      cases hyy
      change RealisedPath P R Γ c₀ (γ, ⟨⟨j, p'', ω₁, .down⟩, ζ'⟩) at hr''
      change subtermAt (argAt P j p'') ω₁ = some (.var y) at hy₁
      by_cases hne : (p'', ω₁) = (q', ω')
      · obtain ⟨h₁, h₂⟩ := Prod.mk.inj hne
        cases h₁
        cases h₂
        exact ⟨j, _, .down, ζ', hr'', by rw [hζ']⟩
      · have hp'' : PositionOn P R j p'' := (RealisedPath.inv h₀ hr'').2.1
        have hstep : RealisedStep P R Γ (γ, ⟨⟨j, p'', ω₁, .down⟩, ζ'⟩)
            (γ, ⟨⟨j, q', ω', .up⟩, ζ'⟩) :=
          ⟨.switch hp'' hp' hne hy₁ hy', hj, fun _ => rfl, fun hc => nomatch hc.1⟩
        exact ⟨j, ω', .up, ζ', Relation.ReflTransGen.tail hr'' hstep, by rw [hζ']⟩

/-- **Reached sites pass between two places of one variable** (the paper's sharing moves), from
the same start. -/
theorem ReachedSite.of_varPlaceOn {x : Nat} {s s' : Occurrence × Address} {ζ : Address}
    (h : ReachedSite P R Γ s.1 (ζ ++ s.2)) (hs : VarPlaceOn P R Γ x s)
    (hs' : VarPlaceOn P R Γ x s') : ReachedSite P R Γ s'.1 (ζ ++ s'.2) :=
  let ⟨c₀, j, α, d, ξ, h₀, hr, hω⟩ := h
  let ⟨j', α', d', ξ', hr', hω'⟩ := ReachedFrom.of_varPlaceOn h₀ ⟨j, α, d, ξ, hr, hω⟩ hs hs'
  ⟨c₀, j', α', d', ξ', h₀, hr', hω'⟩

/-- **A reached site gives a realised run whose stack grows by its depth**: some run of the
automaton, realised by `Γ`, goes from a state `↑` with the empty stack to a stack whose length is
the depth of the site. -/
theorem ReachedSite.exists_realisedRun {o : Occurrence} {ω : Address}
    (h : ReachedSite P R Γ o ω) :
    ∃ s n γ, IsRun P R s n ∧ Realises Γ s n γ ∧ (s 0).state.dir = .up ∧ (s 0).stack = [] ∧
      (s n).stack.length = ω.length := by
  obtain ⟨c₀, j, α, d, ξ, h₀, hr, rfl⟩ := h
  have hc : ∃ c, RealisedPath P R Γ c₀ c ∧ c.2.stack.length = (ξ.reverse ++ α).length := by
    cases d with
    | up =>
      obtain ⟨hj, hpl⟩ := RealisedPath.inv h₀ hr
      refine ⟨_, RealisedPath.ascend hj α hpl hr, ?_⟩
      simp only [List.length_append, List.length_reverse]
      omega
    | down =>
      obtain ⟨_, _, -, hr'⟩ := RealisedPath.down_cases h₀ hr rfl
      exact ⟨_, hr', by simp [siteAddr]; omega⟩
  obtain ⟨c, hc, hlen⟩ := hc
  obtain ⟨s, n, γ, hs, hreal, h0, -, hn, -⟩ := RealisedPath.exists_realises h₀ hc
  exact ⟨s, n, γ, hs, hreal, by rw [h0]; exact h₀.2.1, by rw [h0]; exact h₀.2.2.1,
    by rw [hn, hlen]⟩

/-- **A reached site gives a run whose stack grows by its depth**: some run of the automaton goes
from the empty stack to a stack whose length is the depth of the site. -/
theorem ReachedSite.exists_run {o : Occurrence} {ω : Address} (h : ReachedSite P R Γ o ω) :
    ∃ s n, IsRun P R s n ∧ (s 0).stack = [] ∧ (s n).stack.length = ω.length :=
  let ⟨s, n, _, hs, _, _, h0, hn⟩ := h.exists_realisedRun
  ⟨s, n, hs, h0, hn⟩

end Closure

/-! ## (H) implies `H_{2|P|}` without internal switches -/

/-- **Rows 2 and 4 rest on address pumping** (Theorem 7.12, RES-082, Section 7.7, and the proof of
row 4 in Appendix A.6): if no transition of the address automaton of a finite programme `P` on
`R` is an internal switch, then (H) implies `H_{2|P|}`. Every reached
site has depth less than `2|P|`, by Lemma 7.7(3); pruning a unifier at the other sites gives the
ground unifier. The symbol `c` plays the paper's `nil`. -/
theorem satisfiesHeight_of_noInternalSwitch [Fintype ι] {P : ι → Clause Symbol}
    {R : Symbol → Prop} (c : Symbol) (hsw : ∀ x y, Transition P R x y → ¬ IsInternalSwitch x y)
    (hH : SatisfiesH P R) : SatisfiesHeight P R (2 * sizeOnR P R) := by
  intro Γ hΓ
  obtain ⟨θ, hθ⟩ := hH Γ hΓ
  refine exists_ground_unifier_of_closed c hΓ hθ (L := ReachedSite P R Γ)
    (fun _ _ _ hl h => h.of_linked hΓ hl) (fun _ _ _ _ hs hs' h => h.of_varPlaceOn hs hs')
    (fun _ _ _ _ ho hR hu hv => reachedSite_of_labelled ho hR hu hv) (fun o ω h => ?_)
  by_contra hlt
  obtain ⟨s, n, hs, h0, hn⟩ := h.exists_run
  refine IsRun.not_satisfiesH hs (fun i hi => hsw _ _ (hs.2 i hi)) (Nat.zero_le n) le_rfl ?_ hH
  rw [h0, hn]
  simp only [List.length_nil, Nat.zero_add]
  omega

end AddressAutomaton

end Matchings
end Contraction
