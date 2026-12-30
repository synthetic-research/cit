import TranscendentalSyntaxMathlib.Width.TwoClauseCounts

/-!
# One flow and the swap

Corollary 7.21 "One flow and the swap" (RES-137) of Paper IV (Resources), Section 7.9 ("Two
positions per index"), with its proof (Appendix A.6), for one-symbol programmes. Let `b` be a
symbol and `S = [b⁻((y, y')), b⁺((y', y))]` the swap, here the rotation `C_2` (`rotationFlow 1`,
`rotationFlow_one`) with `y = 0` and `y' = 1`: a swap in the sense of `IsSwap`
(`Width/SlotForms.lean`, a module that this one does not import). For a flow
`f = [b⁻(t), b⁺(t')]`, `f + S` is the programme of the two flows `f` and `S` (`flowAndSwap`).
The programme `g + C_k` of Lemma 7.22 "Shared values" (`gcFlows`, `Width/FlowAndRotation.lean`)
is another encoding of a flow and a rotation, on tuples that end in a designated symbol `nil`; it
is not reused, as the printed swap has no `nil`.

* **The corollary** (`one_flow_and_swap`): (H) implies `UH` on `R` for every finite one-symbol
  programme on `R`, on the symbol `b`, in which every negative position is a partner of every
  positive one, exactly when the following holds for every flow `f` such that, in `f + S`, every
  negative position is a partner of every positive one: if `f + S` satisfies (H) on `R`, the
  flows of its words are finitely many, up to renaming.
* **Only if.** `f + S` is such a programme, and `UH` makes the flows of its words finitely many
  (`OneSymbol.uniformHeight_iff_words`, from Proposition 7.19 "Route flows" (1), RES-130).
* **If** (`OneSymbol.uniformHeight_of_flowAndSwap`). Theorem 7.20 "Two clauses suffice" (RES-131)
  gives `Q`, and, applied to `Q` with its two indices, the programme `f + S`, with `f := G × C_k`
  (`twoClauseFlows_eq_flowAndSwap`), each with the same properties. (H) holds for all three, so
  the flows of the words of `f + S` are finitely many, by assumption. So `f + S` satisfies `UH`,
  and so do `Q` and `P`, by Theorem 7.20(3). The indices with positions of `P` are listed by
  `exists_enumeration`; when there are none, `P` satisfies `UH` at once.

Readings.

* **One symbol.** The corollary speaks of every finite programme and every set `R` such that each
  index has at most two positions on `R`. Proposition 7.19(4) reduces these to the one-symbol
  programmes on `{b}` in which every negative position is a partner of every positive one, by
  hand, with Proposition 7.19(1) for the programmes that are not one-symbol; conversely, a
  one-symbol programme has at most two positions per index (`OneSymbol.only`). So the corollary
  is stated here for one-symbol programmes. Their indices form a finite type of the lowest
  universe, `Type`; the direction "if" holds in any universe.
* **The set `R`.** The statements hold for every set `R` that contains `b`; the paper's is `{b}`.
* **The swap.** `S` is read as `C_2`, with the variables `0` and `1`. Any two different variables
  give `f + S` up to a renaming of the variables of its clause `S`, which changes neither the
  partners nor (H), and changes the flows of the words only by renamings; this is by hand.
* **Finitely many flows.** "The flows of its words are finitely many, up to renaming" is read as
  the existence of a list that covers them, up to renaming (`CoversWords`).

Uses, from the core: `Clause`; `Term` with `var` and `pair`; `ResourceInteraction.programme`. From
this package: `Width/RouteFlows.lean` (`OneSymbol` with the field `mem`, `HasPosition`,
`hasPosition_flowsOn`, `oneSymbol_flowsOn`), `Width/WordMatchings.lean` (`flowsOn`),
`Width/Matchings.lean` (`SatisfiesH`, `UniformHeight`), `Width/ProgrammeWords.lean` (`Partners`,
`CoversWords`), `Width/SlotProducts.lean` (`rotationFlow`), `Width/TwoClauses.lean` (`parallelFlow`,
`twoClauseFlows`, `twoClauses`, `OneSymbol.twoClauses_one`, `OneSymbol.satisfiesH_iff_twoClauses`),
`Width/TwoClauseCounts.lean` (`OneSymbol.uniformHeight_iff_twoClauses`) and `Width/WordHeights.lean`
(`OneSymbol.uniformHeight_iff_words`). From Mathlib:
`Fintype` with `card_pos_iff` and `equivFinOfCardEq`; `Equiv.symm` and `Equiv.symm_apply_apply`,
for the equivalences `≃`; `LT.lt.ne'`. From Lean's library, besides the rules of equality and of
the connectives: `Nat.exists_eq_add_one_of_ne_zero`, `Subtype` with `val`, `Nonempty`, `Fin`,
`Bool`, `decide` and `funext`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourcePath ResourceInteraction GroundBasis GradedFlows

universe u v

variable {Symbol : Type v}

/-- **The flows of the programme `f + S`** (Corollary 7.21 "One flow and the swap", RES-137): the
flow `f` at `true`, and the swap `S` at `false`, here the rotation `C_2`. -/
def flowAndSwap (f : Term Symbol × Term Symbol) : Bool → Term Symbol × Term Symbol
  | true => f
  | false => rotationFlow 1

/-- **The swap** `S = [b⁻((y, y')), b⁺((y', y))]` is the rotation `C_2`, with `y = 0` and
`y' = 1`: `rotationFlow 1` is a swap in the sense of `IsSwap` (`Width/SlotForms.lean`). The
programme `g + C_k` of Lemma 7.22 (`gcFlows`) encodes the rotation on tuples that end in `nil`. -/
theorem rotationFlow_one :
    (rotationFlow 1 : Term Symbol × Term Symbol) =
      (.pair (.var 0) (.var 1), .pair (.var 1) (.var 0)) :=
  rfl

/-- **`G + C_2` is `f + S`**: the flows of the programme of Theorem 7.20 for an enumeration `e` of
two indices are those of `f + S`, with `f` the parallel flow of `F` along `e`. -/
theorem twoClauseFlows_eq_flowAndSwap {ι : Type u} (F : ι → Term Symbol × Term Symbol)
    (e : Fin (1 + 1) → ι) : twoClauseFlows F e = flowAndSwap (parallelFlow F e) := by
  funext c
  cases c <;> rfl

/-- **An enumeration**: when some member of a finite type has the property `Pos`, a function on
`Fin (n + 1)`, for some `n`, takes exactly the members with `Pos` as values. -/
theorem exists_enumeration {ι : Type u} [Fintype ι] (Pos : ι → Prop) (h : ∃ i, Pos i) :
    ∃ (n : Nat) (e : Fin (n + 1) → ι), ∀ i, Pos i ↔ ∃ l, e l = i := by
  classical
  obtain ⟨i₀, hi₀⟩ := h
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero
    (Fintype.card_pos_iff.mpr ⟨(⟨i₀, hi₀⟩ : {i // Pos i})⟩).ne'
  obtain ⟨σ⟩ : Nonempty ({i // Pos i} ≃ Fin (n + 1)) := ⟨Fintype.equivFinOfCardEq hn⟩
  refine ⟨n, fun l => (σ.symm l).1, fun i =>
    ⟨fun hi => ⟨σ ⟨i, hi⟩, congrArg Subtype.val (σ.symm_apply_apply ⟨i, hi⟩)⟩, ?_⟩⟩
  rintro ⟨l, rfl⟩
  exact (σ.symm l).2

/-- **Corollary 7.21 "One flow and the swap", the direction "if"** (RES-137) of Paper IV
(Resources), Section 7.9: let `P` be a finite one-symbol programme on `R`, on the symbol `b`, in
which every negative position is a partner of every positive one, and let `P` satisfy (H) on `R`.
If, for every flow `f` such that, in `f + S`, every negative position is a partner of every
positive one and `f + S` satisfies (H) on `R`, the flows of the words of `f + S` are finitely
many, up to renaming, then `P` satisfies `UH` on `R`. -/
theorem OneSymbol.uniformHeight_of_flowAndSwap {ι : Type u} [Fintype ι] {P : ι → Clause Symbol}
    {R : Symbol → Prop} {b : Symbol} {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}
    (hP : OneSymbol P R b E negAt posAt)
    (hpart : ∀ i i', HasPosition P R i → HasPosition P R i' → Partners E i i')
    (hH : SatisfiesH P R)
    (hS : ∀ f : Term Symbol × Term Symbol, (∀ c c', Partners (flowAndSwap f) c c') →
      SatisfiesH (programme (flowsOn b (flowAndSwap f))) R →
        ∃ M, CoversWords (flowAndSwap f) M) :
    UniformHeight P R := by
  by_cases hex : ∃ i, HasPosition P R i
  · obtain ⟨n, e, he⟩ := exists_enumeration (HasPosition P R) hex
    obtain ⟨hQ, hpartQ, -⟩ := hP.twoClauses_one hpart he
    have hHQ := (hP.satisfiesH_iff_twoClauses hpart he).mp hH
    have hpartQ' : ∀ c c', HasPosition (twoClauses b E e) R c →
        HasPosition (twoClauses b E e) R c' → Partners (twoClauseFlows E e) c c' :=
      fun c c' _ _ => hpartQ c c'
    have he' : ∀ c, HasPosition (twoClauses b E e) R c ↔
        ∃ l : Fin (1 + 1), decide (l = 0) = c := fun c =>
      ⟨fun _ => by cases c; exacts [⟨1, rfl⟩, ⟨0, rfl⟩], fun _ => hasPosition_flowsOn hP.mem _ c⟩
    obtain ⟨hS', hpartS, -⟩ := hQ.twoClauses_one hpartQ' he'
    have hHS := (hQ.satisfiesH_iff_twoClauses hpartQ' he').mp hHQ
    rw [twoClauseFlows_eq_flowAndSwap] at hpartS
    obtain ⟨M, hM⟩ := hS _ hpartS (by rw [← twoClauseFlows_eq_flowAndSwap]; exact hHS)
    have hUS := (hS'.uniformHeight_iff_words hHS).mpr
      ⟨M, fun j js _ _ a a' hf => hM j js a a' (by rw [← twoClauseFlows_eq_flowAndSwap]; exact hf)⟩
    exact (hP.uniformHeight_iff_twoClauses hpart he hH).mpr
      ((hQ.uniformHeight_iff_twoClauses hpartQ' he' hHQ).mpr hUS)
  · exact (hP.uniformHeight_iff_words hH).mpr ⟨[], fun j _ hj => absurd ⟨j, hj⟩ hex⟩

/-- **Corollary 7.21 "One flow and the swap"** (RES-137) of Paper IV (Resources), Section 7.9, on
one-symbol programmes: (H) implies `UH` on `R` for every finite one-symbol programme on `R`, on
the symbol `b`, in which every negative position is a partner of every positive one, exactly when
the following holds for every flow `f` such that, in `f + S`, every negative position is a
partner of every positive one: if `f + S` satisfies (H) on `R`, the flows of its words are
finitely many, up to renaming. The paper's set is `R = {b}`. -/
theorem one_flow_and_swap {R : Symbol → Prop} {b : Symbol} (hR : R b) :
    (∀ (ι : Type) [Fintype ι] (P : ι → Clause Symbol) (E : ι → Term Symbol × Term Symbol)
      (negAt posAt : ι → Nat), OneSymbol P R b E negAt posAt →
        (∀ i i', HasPosition P R i → HasPosition P R i' → Partners E i i') →
          SatisfiesH P R → UniformHeight P R) ↔
      ∀ f : Term Symbol × Term Symbol, (∀ c c', Partners (flowAndSwap f) c c') →
        SatisfiesH (programme (flowsOn b (flowAndSwap f))) R →
          ∃ M, CoversWords (flowAndSwap f) M := by
  constructor
  · intro h f hpart hH
    have hP := oneSymbol_flowsOn hR (flowAndSwap f)
    obtain ⟨M, hM⟩ := (hP.uniformHeight_iff_words hH).mp
      (h Bool _ _ _ _ hP (fun c c' _ _ => hpart c c') hH)
    exact ⟨M, fun j js a a' hf =>
      hM j js (hasPosition_flowsOn hR _ j) (fun j' _ => hasPosition_flowsOn hR _ j') a a' hf⟩
  · intro h ι _ P E negAt posAt hP hpart hH
    exact hP.uniformHeight_of_flowAndSwap hpart hH h

end Matchings
end Contraction
