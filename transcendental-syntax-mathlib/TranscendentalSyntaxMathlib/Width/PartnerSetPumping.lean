import TranscendentalSyntaxMathlib.Width.LinearArguments
import TranscendentalSyntaxMathlib.Width.PartnerSetMatchings

/-!
# Row 4 for a partner set

The step "row 4 for this partner set" in the proof of the third sentence of Proposition 7.15(1)
"Contraction" (RES-083) of Paper IV (Resources), Section 7.8 ("Reductions"), Appendix A.6: row 4
("linear") of Table 5 of Theorem 7.12 (RES-082), read for the matchings for a partner set `J`
(`IsMatchingFor`). When the arguments on `R` at the positions in pairs of `J` are linear, (H) for
`J` holds exactly when `H_{2|P|}` for `J` does (`satisfiesHFor_iff_satisfiesHeightFor`). The same
argument shows that row 4 itself needs linear arguments only at the positions that have a partner
on `R` (`satisfiesH_iff_of_linear_at_partners`).

* **`H_d` for a partner set** (`SatisfiesHeightFor`, `SatisfiesHeightFor.satisfiesHFor`,
  `SatisfiesHeightFor.mono`): every matching for `J` has a ground unifier within height `d`
  (`HasGroundUnifier`); it implies (H) for `J`, and `H_{d'}` for `J` when `d ≤ d'`.
* **The crossings of a run realised by a matching for `J` join pairs of `J`** (`CrossingsIn`,
  `Realises.crossingsIn`): each crossing follows a link of the matching, which joins a pair of `J`,
  in one order or the other, and `J` is symmetric.
* **Such a run has no internal switch** (`IsRun.partnered_of_down`,
  `IsRun.noInternalSwitch_of_crossingsIn`): a run from a state `↑` reaches a state `↓` only by a
  crossing, followed by descents that keep the position, so each state `↓` lies at a position in a
  pair of `J`. An internal switch leaves a state `↓`, and the argument there is linear, so the
  switch is not internal (`Transition.not_internalSwitch_of_linear`).
* **The pumped matching is a matching for `J`** (`LinksFollowCrossings.isMatchingFor`): the
  matching of the closed walk that Lemma 7.7(3) builds (`IsRun.exists_not_solvable`) has a link for
  each of some crossings of the run (`LinksFollowCrossings`), so its links join pairs of `J`.
* **Row 4 for `J`** (`satisfiesHeightFor_of_linear`, `satisfiesHFor_iff_satisfiesHeightFor`): as
  in the proof of row 4 (`satisfiesHeight_of_noInternalSwitch`), each reached site of a matching
  for `J` gives a realised run from the empty stack to a stack as long as its depth
  (`ReachedSite.exists_realisedRun`). Were the depth at least `2|P|`, Lemma 7.7(3) would give a
  matching for `J` that is not solvable, against (H) for `J`. So the depths are less than `2|P|`,
  and pruning gives the ground unifier (`exists_ground_unifier_of_closed`).
* **Row 4 needs linearity only at partnered positions** (`satisfiesH_iff_of_linear_at_partners`):
  for the partner set of all pairs of partners on `R`, the matchings for it are the matchings of
  `P` on `R`, so (H) holds exactly when `H_{2|P|}` does as soon as every argument on `R` that has
  a partner on `R` is linear. Row 4 asks this of every argument on `R`.

Readings:
* The bound is `2|P|`, for `|P|` the sum of the sizes of the arguments on `R` (`sizeOnR`), as
  in row 4; for the programme of the decorations it is the proof's `2|P^dec|`.
* Of the partner set, only the symmetry of `J` is used: a matching for `J` is a matching of `P`
  on `R`, whose links join partners anyway.
* The proof asks that "the exposed arguments of the decorations" be linear; the theorem here asks
  it only of the arguments on `R` at positions in pairs of `J`, those that a matching for `J` can
  link.

Uses, from the core: `Clause`; `Literal` with `symbol`, `arg`, `Complementary`,
`Complementary.symm`; `Interaction` with `instances`, `links`, `literal` and `Linked`;
`ResourceOverlay.Linear`. From this package: `Width/LinearArguments.lean`
(`Transition.not_internalSwitch_of_linear`), `Width/PartnerSetMatchings.lean` (`IsMatchingFor`
with the fields `matching` and `inner`, `SatisfiesHFor`), `Width/InnerComponents.lean`
(`IsInnerLink`), `Width/ReachedSites.lean` (`ReachedSite`, `ReachedSite.exists_realisedRun`,
`ReachedSite.of_linked`, `ReachedSite.of_varPlaceOn`, `reachedSite_of_labelled`),
`Width/PrunedUnifiers.lean` (`exists_ground_unifier_of_closed`), `Width/AddressPumping.lean`
(`IsRun.exists_not_solvable`), `Width/RunMatchings.lean` (`LinksFollowCrossings`),
`Width/AddressAutomaton.lean` (`Situation` with `state` and `stack`, `State` with `index`, `pos`
and `dir`, `Direction`, `Transition.of_dir_eq`, `dir_up_of_not_crossing`, `IsRun`, `Realises`
with the fields `index` and `link`, `IsCrossing`, `NoInternalSwitch`), `Width/Cells.lean`
(`HasGroundUnifier`), `Width/CycleRankOne.lean` (`sizeOnR`), `Width/RouteFlows.lean`
(`literalAt`, `exists_of_literal_eq_some`) and `Width/Matchings.lean` (`IsMatching` with the field
`partners`, `SatisfiesH`, `SatisfiesHeight`, `SatisfiesHeight.satisfiesH`). From Lean's library,
besides the rules of equality and of the connectives: `Fintype`, `Option.some.inj`,
`List.length_nil`, `Nat.zero_add`, `Nat.zero_le`, `Nat.le_trans` and `le_rfl`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## `H_d` for a partner set -/

/-- **`H_d` for a partner set `J`** (Definition 7.2, RES-072, read for `J` as Section 7.8 reads
(H) for it): every matching of `P` for `J` has a ground unifier under which every argument on `R`
of every instance has height at most `d`. -/
def SatisfiesHeightFor (P : ι → Clause Symbol) (R : Symbol → Prop)
    (J : ι × Nat → ι × Nat → Prop) (d : Nat) : Prop :=
  ∀ Γ : TranscendentalSyntax.Interaction ι, IsMatchingFor P R J Γ → HasGroundUnifier P R Γ d

/-- `H_d` for `J` implies (H) for `J`, as `H_d` implies (H). -/
theorem SatisfiesHeightFor.satisfiesHFor {P : ι → Clause Symbol} {R : Symbol → Prop}
    {J : ι × Nat → ι × Nat → Prop} {d : Nat} (h : SatisfiesHeightFor P R J d) :
    SatisfiesHFor P R J := fun Γ hΓ =>
  let ⟨σ, hσ, _⟩ := h Γ hΓ
  ⟨σ, hσ⟩

/-- `H_d` for `J` implies `H_{d'}` for `J` when `d ≤ d'`. -/
theorem SatisfiesHeightFor.mono {P : ι → Clause Symbol} {R : Symbol → Prop}
    {J : ι × Nat → ι × Nat → Prop} {d d' : Nat} (h : SatisfiesHeightFor P R J d) (hd : d ≤ d') :
    SatisfiesHeightFor P R J d' := fun Γ hΓ =>
  let ⟨σ, hσ, hg, hh⟩ := h Γ hΓ
  ⟨σ, hσ, hg, fun o a ho hR => Nat.le_trans (hh o a ho hR) hd⟩

namespace AddressAutomaton

/-! ## Runs whose crossings join pairs of `J` -/

section Crossings

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {J : ι × Nat → ι × Nat → Prop}
  {s : Nat → Situation ι} {n : Nat}

/-- **The crossings of the run `s` of length `n` join pairs of `J`**: each crossing goes from a
position to a position that `J` pairs with it. -/
def CrossingsIn (J : ι × Nat → ι × Nat → Prop) (s : Nat → Situation ι) (n : Nat) : Prop :=
  ∀ c < n, IsCrossing (s c) (s (c + 1)) →
    J ((s c).state.index, (s c).state.pos) ((s (c + 1)).state.index, (s (c + 1)).state.pos)

/-- **A run realised by a matching for `J` crosses along pairs of `J`**: each crossing follows a
link, whose positions form a pair of `J`, in one order or the other, and `J` is symmetric. -/
theorem Realises.crossingsIn {Γ : TranscendentalSyntax.Interaction ι} {γ : Nat → Nat}
    (hJ : ∀ {r r' : ι × Nat}, J r r' → J r' r) (hinner : ∀ l ∈ Γ.links, IsInnerLink J Γ l)
    (hr : Realises Γ s n γ) : CrossingsIn J s n := by
  intro c hc hx
  have h₁ := hr.index c hc.le
  have h₂ := hr.index (c + 1) hc
  rcases hr.link c hc hx with hl | hl
  · obtain ⟨i, i', hi, hi', hJl⟩ := hinner _ hl
    obtain rfl := Option.some.inj (hi.symm.trans h₁)
    obtain rfl := Option.some.inj (hi'.symm.trans h₂)
    exact hJl
  · obtain ⟨i, i', hi, hi', hJl⟩ := hinner _ hl
    obtain rfl := Option.some.inj (hi.symm.trans h₂)
    obtain rfl := Option.some.inj (hi'.symm.trans h₁)
    exact hJ hJl

/-- **The states `↓` of a run from a state `↑` lie at positions in pairs of `J`** when its
crossings join pairs of `J`: a state `↓` is reached by a crossing, into a position paired with the
one it leaves, followed by descents, which keep the position. -/
theorem IsRun.partnered_of_down (hJ : ∀ {r r' : ι × Nat}, J r r' → J r' r)
    (hs : IsRun P R s n) (h0 : (s 0).state.dir = .up) (hc : CrossingsIn J s n) :
    ∀ i ≤ n, (s i).state.dir = .down → ∃ r, J ((s i).state.index, (s i).state.pos) r := by
  intro i
  induction i with
  | zero =>
    intro _ hd
    rw [h0] at hd
    exact nomatch hd
  | succ i ih =>
    intro hi hd
    by_cases hx : IsCrossing (s i) (s (i + 1))
    · exact ⟨_, hJ (hc i (by omega) hx)⟩
    · have hdi : (s i).state.dir = .down := by
        cases hdi : (s i).state.dir with
        | down => rfl
        | up =>
          rw [dir_up_of_not_crossing hx hdi] at hd
          exact nomatch hd
      obtain ⟨hidx, hpos, -, -⟩ := (hs.2 i (by omega)).of_dir_eq (hd.trans hdi.symm)
      rw [hidx, hpos]
      exact ih (by omega) hdi

/-- **A run from a state `↑` whose crossings join pairs of `J` has no internal switch** when the
arguments on `R` at the positions in pairs of `J` are linear: an internal switch leaves a state
`↓`, at such a position. -/
theorem IsRun.noInternalSwitch_of_crossingsIn (hJ : ∀ {r r' : ι × Nat}, J r r' → J r' r)
    (hlin : ∀ {r r' : ι × Nat}, J r r' → ∀ a, literalAt P r.1 r.2 = some a → R a.symbol →
      ResourceOverlay.Linear a.arg)
    (hs : IsRun P R s n) (h0 : (s 0).state.dir = .up) (hc : CrossingsIn J s n) :
    NoInternalSwitch s n := fun i hi hsw => by
  obtain ⟨_, hr⟩ := hs.partnered_of_down hJ h0 hc i hi.le hsw.1
  exact (hs.2 i hi).not_internalSwitch_of_linear (hlin hr) hsw

/-- **An interaction whose links follow crossings along pairs of `J` is a matching for `J`**
when it is a matching. -/
theorem LinksFollowCrossings.isMatchingFor {Γ : TranscendentalSyntax.Interaction ι}
    (hl : LinksFollowCrossings Γ s n) (hM : IsMatching P R Γ) (hc : CrossingsIn J s n) :
    IsMatchingFor P R J Γ :=
  ⟨hM, fun l hlΓ => by
    obtain ⟨c, hcn, hx, h₁, h₂, h₃, h₄⟩ := hl l hlΓ
    exact ⟨_, _, h₁, h₃, by rw [h₂, h₄]; exact hc c hcn hx⟩⟩

end Crossings

end AddressAutomaton

/-! ## Row 4 for a partner set -/

section Row

open AddressAutomaton

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {J : ι × Nat → ι × Nat → Prop}

/-- **Row 4 for a partner set, (H) gives `H_{2|P|}`** (the proof of Proposition 7.15(1), RES-083,
Appendix A.6, "row 4 for this partner set"; Theorem 7.12, row 4, RES-082): let `J` be symmetric,
and the arguments on `R` at the positions in pairs of `J` linear. Then (H) for `J` implies
`H_{2|P|}` for `J`. Every reached site of a matching for `J` has depth less than `2|P|`, by
Lemma 7.7(3) on a realised run, whose pumped matching is a matching for `J`; pruning a unifier at
the other sites gives the ground unifier. The symbol `c` plays the paper's `nil`. -/
theorem satisfiesHeightFor_of_linear [Fintype ι] (c : Symbol)
    (hJ : ∀ {r r' : ι × Nat}, J r r' → J r' r)
    (hlin : ∀ {r r' : ι × Nat}, J r r' → ∀ a, literalAt P r.1 r.2 = some a → R a.symbol →
      ResourceOverlay.Linear a.arg)
    (hH : SatisfiesHFor P R J) : SatisfiesHeightFor P R J (2 * sizeOnR P R) := by
  intro Γ hΓ
  obtain ⟨θ, hθ⟩ := hH Γ hΓ
  refine exists_ground_unifier_of_closed c hΓ.matching hθ (L := ReachedSite P R Γ)
    (fun _ _ _ hl h => h.of_linked hΓ.matching hl)
    (fun _ _ _ _ hs hs' h => h.of_varPlaceOn hs hs')
    (fun _ _ _ _ ho hR hu hv => reachedSite_of_labelled ho hR hu hv) (fun o ω h => ?_)
  by_contra hlt
  obtain ⟨s, n, γ, hs, hr, hup, h0, hn⟩ := h.exists_realisedRun
  have hc := hr.crossingsIn hJ hΓ.inner
  obtain ⟨W, -, hM, -, -, hns, hlinks⟩ := hs.exists_not_solvable
    (hs.noInternalSwitch_of_crossingsIn hJ hlin hup hc) (Nat.zero_le n) le_rfl (by
      rw [h0, hn]
      simp only [List.length_nil, Nat.zero_add]
      omega)
  exact hns (hH _ (hlinks.isMatchingFor hM hc))

/-- **Row 4 for a partner set** (the proof of Proposition 7.15(1), RES-083, Appendix A.6; Theorem
7.12, row 4, RES-082): for a symmetric `J` such that the arguments on `R` at the positions in
pairs of `J` are linear, a finite programme satisfies (H) for `J` exactly when it satisfies
`H_{2|P|}` for `J`. The symbol `c` plays the paper's `nil`. -/
theorem satisfiesHFor_iff_satisfiesHeightFor [Fintype ι] (c : Symbol)
    (hJ : ∀ {r r' : ι × Nat}, J r r' → J r' r)
    (hlin : ∀ {r r' : ι × Nat}, J r r' → ∀ a, literalAt P r.1 r.2 = some a → R a.symbol →
      ResourceOverlay.Linear a.arg) :
    SatisfiesHFor P R J ↔ SatisfiesHeightFor P R J (2 * sizeOnR P R) :=
  ⟨satisfiesHeightFor_of_linear c hJ hlin, SatisfiesHeightFor.satisfiesHFor⟩

/-- **Row 4 needs linear arguments only where partners are** (Theorem 7.12, row 4, RES-082, with
a weaker hypothesis): if every argument on `R` whose literal has a partner on `R`, a complementary
literal at some position, is linear, then a finite programme satisfies (H) on `R` exactly when it
satisfies `H_{2|P|}`. This is row 4 for the partner set of all pairs of partners on `R`, whose
matchings are the matchings of `P` on `R`. The symbol `c` plays the paper's `nil`. -/
theorem satisfiesH_iff_of_linear_at_partners [Fintype ι] (c : Symbol)
    (hlin : ∀ (j j' : ι) (p p' : Nat) (a b : Literal Symbol), literalAt P j p = some a →
      literalAt P j' p' = some b → R a.symbol → a.Complementary b →
        ResourceOverlay.Linear a.arg) :
    SatisfiesH P R ↔ SatisfiesHeight P R (2 * sizeOnR P R) := by
  -- row 4 for the pairs of positions whose literals are partners on `R`; every matching of `P`
  -- on `R` is a matching for them
  refine ⟨fun hH Γ hΓ => satisfiesHeightFor_of_linear (J := fun r r' => ∃ a b,
      literalAt P r.1 r.2 = some a ∧ literalAt P r'.1 r'.2 = some b ∧ R a.symbol ∧
        a.Complementary b) c ?_ ?_ (fun Γ' hΓ' => hH Γ' hΓ'.matching) Γ ⟨hΓ, fun l hl => ?_⟩,
    SatisfiesHeight.satisfiesH⟩
  · rintro r r' ⟨a, b, ha, hb, hR, hc⟩
    exact ⟨b, a, hb, ha, hc.2.1 ▸ hR, hc.symm⟩
  · rintro r r' ⟨a, b, ha, hb, hR, hc⟩ a' ha' -
    obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
    exact hlin _ _ _ _ _ _ ha hb hR hc
  · obtain ⟨a, b, ha, hb, hR, hc⟩ := hΓ.partners l hl
    obtain ⟨i, hi, ha'⟩ := exists_of_literal_eq_some ha
    obtain ⟨i', hi', hb'⟩ := exists_of_literal_eq_some hb
    exact ⟨i, i', hi, hi', a, b, ha', hb', hR, hc⟩

end Row

end Matchings
end Contraction
