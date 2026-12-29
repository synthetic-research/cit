import TranscendentalSyntaxMathlib.Width.RoutePowers
import TranscendentalSyntaxMathlib.Width.WordTracks

/-!
# Pumping a track that returns

Proposition 7.24 "One orbit" (RES-132) of Paper IV (Resources), Section 7.9 ("Two positions per
index"), with its proof (Appendix A.6), part (2), for the words of a programme with the flows
`E i = (t_i, t'_i)`: the step that rules out "a closed walk of positive weight: words w_0 and w_1
such that w_0 w_1 has the state of w_0, and w_1 leads a marked variable of this state back to
itself with positive weight.
Then L_{w_0 w_1^n} would have a shared variable at depth at least n, for every n. But
E_{w_0 w_1^n} = E_{w_0} E_{w_1^n}, and the flows E_{w_1^n} are finitely many by Proposition
7.19(2), as w_1 is a closed route; so the E_{w_0 w_1^n} are finitely many, up to renaming, a
contradiction." The step before it, that some path of the depth graph holds such a walk when
the depths are unbounded, is left to `Width/OneOrbit.lean`. The tracks are those of
`Width/WordTracks.lean` (`TrackChain`).

* **Tracks compose** (`TrackChain.append`), and **depend on their start only up to renaming**
  (`TrackChain.of_variant`).
* **Pumping** (`TrackChain.pow`): a track along a word `ρ = j :: js` that returns to a renaming of
  its start repeats along every power `ρ^(m+1) = j :: powerTail j js m`, its weight multiplied by
  `m + 1`.
* **Heights along the powers** (`left_height_le_of_powers`): when the flow `[a, b]` of `ρ`
  closes, the left argument of the flow of `w ρ^(m+1)` has height at most
  `hgt(L_w) + |pairs of R_w| + 2^K`, where `K` is the number of pairs of `a` and `b`, whatever
  `m`.
* **No return of positive weight** (`weight_eq_zero_of_return`): a track from a variable of
  `L_w` along a word whose flow closes, back to a renaming of its start, has weight `0`.

Readings.

* (R1) "w_1 is a closed route" is read as "the flow of w_1 closes" (`Closes`), as in Proposition
  7.19(2) (`powers_height_le`), and the pumping asks it only of w_1. For the one-symbol
  programmes of part (2), in which every negative position is a partner of every positive one,
  (H) gives it for every word of indices with a position on R (`OneSymbol.satisfiesH_iff_words`,
  `closes_iff_of_flowOf`), so for each w_1.
* (R2) "Finitely many, up to renaming" is used through the bound on the heights that it gives:
  the left arguments of the flows of the words `w_0 w_1^n` have bounded height.
* (R3) An edge of the depth graph has as weight the largest depth of `z'` in `z[σ]`; a track step
  of `Width/WordTracks.lean` may follow any occurrence of `z'`, with its depth as weight. The
  theorems hold for every track, so for the closed walks of the proof, which follow the deepest
  occurrences.

Uses, from the core: `GroundBasis.Instance`, `Instance.refl` and `GroundBasis.Variant`;
`ProtectedFork.height`; `Term` with `pair` and `var`. From this package: `Width/WordTracks.lean`
(`TrackChain` with `nil` and `snoc`, `TrackStep.of_variant`, `exists_flowOf_of_trackChain`,
`flowOf_pathOf_pair`, `height_step_le`), `Width/RoutePowers.lean` (`powerTail`, `powers_height_le`),
`Width/ClosingRotation.lean` (`Closes`), `Width/ProgrammeWords.lean` (`pathOfWord`,
`pathOfWord_append`, `flowOf_appendPath_iff`), `Width/SharedValues.lean` (`FlowOf`,
`exists_flowOf_iff`, `exists_flowOf_of_realizes`, `realizes_of_flowOf`, `variant_of_flowOf`),
`Width/DisjointFlows.lean` (`realizes_appendPath`, `variant_symm`, `variant_trans`,
`height_of_variant`), `Width/DisjointProducts.lean` (`variant_left`), `Width/Rounds.lean`
(`Address`, `subtermAt`, `length_add_height_le`), `Unification/UnifierHeight.lean`
(`Unifiers.pairNodes`, `Unifiers.length_pairNodes_lt_pow`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath FiniteUnification GroundBasis ProtectedFork Matchings

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## Tracks compose -/

/-- **Two tracks compose** (proof of Proposition 7.24(2), the paths of the depth graph): a track
from `[z, R]` along `u` to `[z', R']`, followed by a track from `[z', R']` along `v` to
`[z'', R'']`, is a track from `[z, R]` along `u ++ v`, whose weight is the sum of the two. -/
theorem TrackChain.append {E : ι → Term Symbol × Term Symbol} {z : Nat} {R : Term Symbol}
    {u : List ι} {n z' : Nat} {R' : Term Symbol} (h₁ : TrackChain E z R u n z' R') :
    ∀ {v : List ι} {m z'' : Nat} {R'' : Term Symbol}, TrackChain E z' R' v m z'' R'' →
      TrackChain E z R (u ++ v) (n + m) z'' R'' := by
  intro v m z'' R'' h₂
  induction h₂ with
  | nil => simpa using h₁
  | snoc _ hs ih =>
    have h := TrackChain.snoc ih hs
    rwa [List.append_assoc, Nat.add_assoc] at h

/-- **A track depends on its start only up to renaming** (in the proof of Proposition 7.24(2),
the states are taken up to renaming): a track from `[z, R]` along `u` gives, from every renaming
`[y, Q]` of `[z, R]`, a track along `u` of the same weight to a renaming of its end. -/
theorem TrackChain.of_variant {E : ι → Term Symbol × Term Symbol} {z : Nat} {R : Term Symbol}
    {u : List ι} {n z' : Nat} {R' : Term Symbol} (h : TrackChain E z R u n z' R') :
    ∀ {y : Nat} {Q : Term Symbol}, Variant (.pair (.var z) R) (.pair (.var y) Q) →
      ∃ (y' : Nat) (Q' : Term Symbol), TrackChain E y Q u n y' Q' ∧
        Variant (.pair (.var z') R') (.pair (.var y') Q') := by
  induction h with
  | nil => exact fun hv => ⟨_, _, .nil, hv⟩
  | snoc _ hs ih =>
    intro y Q hv
    obtain ⟨y₁, Q₁, hc, hv₁⟩ := ih hv
    exact ⟨_, _, .snoc hc (hs.of_variant hv₁), ⟨Instance.refl _, Instance.refl _⟩⟩

/-! ## Pumping -/

/-- **Pumping a track that returns** (proof of Proposition 7.24(2), "a closed walk of positive
weight"): let a track along the word `j :: js` lead `[z, R]` back to a renaming of `[z, R]`. Then,
from every renaming `[y, Q]` of `[z, R]` and for every `m`, a track along the power
`j :: powerTail j js m` of the word, of `m + 1` times the weight, leads back to a renaming of
`[z, R]`. -/
theorem TrackChain.pow {E : ι → Term Symbol × Term Symbol} {z : Nat} {R : Term Symbol} {j : ι}
    {js : List ι} {n z' : Nat} {R' : Term Symbol} (h : TrackChain E z R (j :: js) n z' R')
    (hv : Variant (.pair (.var z') R') (.pair (.var z) R)) :
    ∀ (m : Nat) {y : Nat} {Q : Term Symbol}, Variant (.pair (.var z) R) (.pair (.var y) Q) →
      ∃ (y' : Nat) (Q' : Term Symbol),
        TrackChain E y Q (j :: powerTail j js m) ((m + 1) * n) y' Q' ∧
          Variant (.pair (.var y') Q') (.pair (.var z) R)
  | 0, _, _, hy => by
    obtain ⟨y', Q', hc, hv'⟩ := h.of_variant hy
    refine ⟨y', Q', ?_, variant_trans (variant_symm hv') hv⟩
    rw [Nat.zero_add, Nat.one_mul]
    exact hc
  | m + 1, _, _, hy => by
    obtain ⟨y₁, Q₁, hc₁, hv₁⟩ := h.of_variant hy
    obtain ⟨y', Q', hc, hv'⟩ := TrackChain.pow h hv m (variant_trans (variant_symm hv) hv₁)
    refine ⟨y', Q', ?_, hv'⟩
    rw [show (m + 1 + 1) * n = n + (m + 1) * n by rw [Nat.add_one_mul]; exact Nat.add_comm _ _]
    exact hc₁.append hc

/-! ## Heights along the powers -/

/-- **The left arguments along the powers have bounded height** (proof of Proposition 7.24(2),
"E_{w_0 w_1^n} = E_{w_0} E_{w_1^n}, and the flows E_{w_1^n} are finitely many by Proposition
7.19(2), as w_1 is a closed route"): let `[L, R]` be a flow of the word `j₀ :: js₀`, and let the
flow `[a, b]` of the word `j :: js` close. Then every flow `[L', R']` of the word
`j₀ :: js₀ ++ j :: powerTail j js m` has `L'` of height at most `hgt(L) + |pairs of R| + 2^K`,
where `K` is the number of pairs of `a` and of `b`. -/
theorem left_height_le_of_powers {E : ι → Term Symbol × Term Symbol} {j₀ j : ι}
    {js₀ js : List ι}
    {L R a b : Term Symbol} (hf : FlowOf (pathOfWord E j₀ js₀) L R)
    (hab : FlowOf (pathOfWord E j js) a b) (hc : Closes a b) (m : Nat) {L' R' : Term Symbol}
    (hf' : FlowOf (pathOfWord E j₀ (js₀ ++ j :: powerTail j js m)) L' R') :
    height L' ≤ height L + (Unifiers.pairNodes R).length +
      2 ^ ((Unifiers.pairNodes a).length + (Unifiers.pairNodes b).length) := by
  rw [pathOfWord_append] at hf'
  obtain ⟨x, -, hx⟩ := (realizes_appendPath _ _ _ _).mp (realizes_of_flowOf hf')
  obtain ⟨c, d, hcd⟩ := exists_flowOf_of_realizes hx
  have hK := (powers_height_le E j js hab hc m c d hcd).1
  have hp := (flowOf_appendPath_iff hf hcd L' R').mp hf'
  obtain ⟨σ, hσ⟩ := (exists_flowOf_iff _).mp ⟨L', R', hp⟩
  have hv := variant_of_flowOf hp (flowOf_pathOf_pair L R c d hσ)
  have hstep := height_step_le (b := R) (c := c) hσ L
    (D := height L + (Unifiers.pairNodes R).length + (Unifiers.pairNodes c).length)
    (fun γ z hγ _ => by
      have := length_add_height_le hγ
      omega) (by omega)
  have hpow : (Unifiers.pairNodes c).length + 1 ≤
      2 ^ ((Unifiers.pairNodes a).length + (Unifiers.pairNodes b).length) :=
    (Unifiers.length_pairNodes_lt_pow c).trans (Nat.pow_le_pow_right (by omega) hK)
  rw [height_of_variant (variant_left hv)]
  omega

/-- **No track returns with a positive weight** (proof of Proposition 7.24(2), the
contradiction): a track from a variable `z` of the left argument of a flow `[L, R]` of a word,
along a word `j :: js`, back to a renaming of `[z, R]`, has weight `0` when the flow of that word
closes. Otherwise its powers would put a variable of the left arguments of the flows of the words
`w (j :: js)^(m+1)` deeper than the bound of `left_height_le_of_powers`. -/
theorem weight_eq_zero_of_return {E : ι → Term Symbol × Term Symbol} {j : ι} {js : List ι}
    (hcl : ∀ a b : Term Symbol, FlowOf (pathOfWord E j js) a b → Closes a b)
    {j₀ : ι} {js₀ : List ι} {L R : Term Symbol} {γ : Address} {z : Nat}
    (hf : FlowOf (pathOfWord E j₀ js₀) L R) (hγ : subtermAt L γ = some (.var z))
    {n z' : Nat} {R' : Term Symbol}
    (hc : TrackChain E z R (j :: js) n z' R')
    (hv : Variant (.pair (.var z') R') (.pair (.var z) R)) : n = 0 := by
  obtain ⟨L₁, R₁, -, -, hf₁, -, -, -⟩ :=
    exists_flowOf_of_trackChain hc hf hγ ⟨Instance.refl _, Instance.refl _⟩
  rw [pathOfWord_append] at hf₁
  obtain ⟨x, -, hx⟩ := (realizes_appendPath _ _ _ _).mp (realizes_of_flowOf hf₁)
  obtain ⟨a, b, hab⟩ := exists_flowOf_of_realizes hx
  have hbound : ∀ (m : Nat) {L' R' : Term Symbol},
      FlowOf (pathOfWord E j₀ (js₀ ++ j :: powerTail j js m)) L' R' →
        height L' ≤ height L + (Unifiers.pairNodes R).length +
          2 ^ ((Unifiers.pairNodes a).length + (Unifiers.pairNodes b).length) :=
    fun m _ _ h => left_height_le_of_powers hf hab (hcl a b hab) m h
  generalize height L + (Unifiers.pairNodes R).length +
    2 ^ ((Unifiers.pairNodes a).length + (Unifiers.pairNodes b).length) = D at hbound
  by_contra hn
  obtain ⟨_, _, hcm, -⟩ := hc.pow hv D ⟨Instance.refl _, Instance.refl _⟩
  obtain ⟨L', _, γ', _, hf', hγ', hlen, -⟩ :=
    exists_flowOf_of_trackChain hcm hf hγ ⟨Instance.refl _, Instance.refl _⟩
  have h₁ := hbound D hf'
  have h₂ := length_add_height_le hγ'
  have h₃ : D + 1 ≤ (D + 1) * n := Nat.le_mul_of_pos_right (D + 1) (Nat.pos_of_ne_zero hn)
  generalize (D + 1) * n = P at h₃ hlen
  omega

end GradedFlows
end Contraction
