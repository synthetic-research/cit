import Mathlib.Order.Lattice.Nat
import TranscendentalSyntaxMathlib.Width.HeightDecision
import TranscendentalSyntaxMathlib.Width.RouteHeights
import TranscendentalSyntaxMathlib.Width.SlotHeights

/-!
# Slots: (H) is `H_(2m - 1)`, and is decidable

Theorem "Slots"(2) of Paper IV (Resources) at main 556a49f3, Section 7.10 ("Slots and
doubling"), and rows 16 and 17 of Theorem 7.12 ("Decidable fragments"), for one-symbol programmes
on `R` over the symbol `b` (`OneSymbol`, Section 7.9), with finitely many indices.

* **Rows 16 and 17** (`SlotsOn`, `SlotFormOn`). Row 17: the flow of each index with a position on
  `R` is in sink-slot form at one cut with its sinks, or is the swap; if the swap occurs, the cut
  is symmetric and its sinks are closed under `a ↦ ā`. Row 16: the same with slot form, a cut with
  no sinks. The cut and its sinks are one marked tree (`Cut`, `Width/SlotForms.lean`); the cut
  `node c₀ c₀` is the symmetric cut whose sinks are closed under `a ↦ ā`.
* **The flows of the words are finitely many**, up to renaming (`SlotsOn.word_flows_cover`), and
  the sizes of their arguments are bounded (`SlotsOn.bddAbove_wordSizes`). So, when some index has
  a position, the largest size `m` exists: it is `sSup (wordSizes P R E)`
  (`SlotsOn.isGreatest_wordSizes`).
* **(H) is `H_(2m - 1)`** (`OneSymbol.slots_satisfiesH_iff`). For any one-symbol programme, (H)
  gives `H_(m - 1)` as soon as `m` bounds the sizes of the arguments of the flows of the words
  (`OneSymbol.satisfiesHeight_pred_of_sizes`), by Proposition "Route flows"(1)
  (`OneSymbol.connected_height_le`): a term of size at most `m` has at most `(m - 1)/2` pairs. This
  is sharper than the printed `2m - 1`, which follows (`OneSymbol.satisfiesH_iff_of_sizes`).
* **The check and the decision** (`slotsCheck`, `OneSymbol.slotsCheck_iff`,
  `OneSymbol.decideSatisfiesHOfSlots`): (H) holds exactly when `heightCheck` passes at
  `2^(B + 1)`, where `B = slotsBound c E js₀`, computed from the flows of the indices with a
  position, bounds the heights of the arguments of the flows of the words
  (`slots_word_heights_le`, `Width/SlotHeights.lean`). The paper decides `H_(2m - 1)` after
  computing `m` by closing the flows under products; here `m` is not computed, and the check runs
  at the larger height `2^(B + 1)`. No bound on the running time is proved; rows 16 and 17 state
  none.

Whether a programme lies in row 16 or 17, that is, the search for a cut and its sinks, is not
formalised: the checks take the cut as an argument.

Uses, from this package: `Width/SlotHeights.lean` (`slots_word_heights_le`,
`slots_word_flows_cover`, `slotsBound`, `flowOf_one`), `Width/SlotForms.lean` (`Cut`,
`SinkSlotForm`, `SlotForm`, `IsSwap`, `Cut.Symmetric`, `Cut.NoSinks`), `Width/RouteHeights.lean`
(`OneSymbol.connected_height_le`, `satisfiesHeight_of_connected`,
`OneSymbol.satisfiesHeight_of_route_heights`), `Width/HeightDecision.lean` (`heightCheck`,
`OneSymbol.heightCheck_iff`, `positionIndices`, `OneSymbol.mem_positionIndices`),
`Width/RouteFlows.lean` (`OneSymbol`, `HasPosition`, `literalAt`), `Width/Matchings.lean`
(`SatisfiesH`, `SatisfiesHeight`, `HeightsAtMost`, `hgt`, `hgt_le`), `Width/Potential.lean`
(`Residuals.nodes_add_one_le_pow`) and `Unification/UnifierHeight.lean`
(`Unifiers.nodes_eq_pairs`, `Unifiers.height_le_pairs`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourcePath ResourceInteraction FiniteUnification GroundBasis
  ProtectedFork ResourceOverlay GradedFlows

universe u v
variable {ι : Type u} {Symbol : Type v}

section Slots

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {b : Symbol}
  {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}

/-- **The condition of row 17** of Theorem 7.12 of Paper IV, at the cut `c` with its sinks: the
flow of each index with a position on `R` is in sink-slot form at `c`, or is the swap, and then
`c` is symmetric with its sinks closed under `a ↦ ā`. -/
def SlotsOn (P : ι → Clause Symbol) (R : Symbol → Prop) (E : ι → Term Symbol × Term Symbol)
    (c : Cut) : Prop :=
  ∀ i, HasPosition P R i → SinkSlotForm c (E i) ∨ (IsSwap (E i) ∧ c.Symmetric)

/-- **The condition of row 16** of Theorem 7.12 of Paper IV, at the cut `c`: that of row 17 at a
cut with no sinks, so that each flow that is not the swap is in slot form at `c`. -/
def SlotFormOn (P : ι → Clause Symbol) (R : Symbol → Prop) (E : ι → Term Symbol × Term Symbol)
    (c : Cut) : Prop :=
  c.NoSinks ∧ SlotsOn P R E c

/-- Row 16 lies in row 17. -/
theorem SlotFormOn.slotsOn {c : Cut} (h : SlotFormOn P R E c) : SlotsOn P R E c :=
  h.2

/-- Under the condition of row 16, each flow is in slot form at the cut, or is the swap at a
symmetric cut. -/
theorem SlotFormOn.slotForm {c : Cut} (h : SlotFormOn P R E c) {i : ι} (hi : HasPosition P R i) :
    SlotForm c (E i) ∨ (IsSwap (E i) ∧ c.Symmetric) :=
  (h.2 i hi).imp_left fun hf => ⟨h.1, hf⟩

/-- **The sizes of the arguments of the flows of the words** of `P` on `R`, words of indices with
a position. -/
def wordSizes (P : ι → Clause Symbol) (R : Symbol → Prop) (E : ι → Term Symbol × Term Symbol) :
    Set Nat :=
  {n | ∃ j js u u', HasPosition P R j ∧ (∀ j' ∈ js, HasPosition P R j') ∧
    FlowOf (pathOfWord E j js) u u' ∧ (n = nodes u ∨ n = nodes u')}

/-- **Theorem "Slots"(2), the finiteness** (Paper IV (Resources) at main 556a49f3,
Section 7.10): under the condition of row 17, the flows of the words are finitely many, up to
renaming. -/
theorem SlotsOn.word_flows_cover [Fintype ι] {c : Cut} (hs : SlotsOn P R E c) :
    ∃ M : List (Term Symbol), ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
      ∀ u u', FlowOf (pathOfWord E j js) u u' → ∃ G ∈ M, Variant (.pair u u') G :=
  slots_word_flows_cover (J := HasPosition P R) hs (js₀ := (Finset.univ : Finset ι).toList)
    fun i _ => Finset.mem_toList.mpr (Finset.mem_univ i)

/-- Under the condition of row 17, the sizes of the arguments of the flows of the words are at
most `2^(B + 1)`, with `B = slotsBound c E js₀` for the list `js₀` of all the indices. -/
theorem SlotsOn.le_of_mem_wordSizes [Fintype ι] {c : Cut} (hs : SlotsOn P R E c) {n : Nat}
    (hn : n ∈ wordSizes P R E) :
    n ≤ 2 ^ (slotsBound c E (Finset.univ : Finset ι).toList + 1) := by
  obtain ⟨j, js, u, u', hj, hjs, hf, hn⟩ := hn
  obtain ⟨h₁, h₂⟩ := slots_word_heights_le (J := HasPosition P R) hs
    (js₀ := (Finset.univ : Finset ι).toList) (fun i _ => Finset.mem_toList.mpr (Finset.mem_univ i))
    j js hj hjs u u' hf
  have e₁ := Residuals.nodes_add_one_le_pow u
  have e₂ := Residuals.nodes_add_one_le_pow u'
  have p₁ : 2 ^ (height u + 1) ≤ 2 ^ (slotsBound c E (Finset.univ : Finset ι).toList + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have p₂ : 2 ^ (height u' + 1) ≤ 2 ^ (slotsBound c E (Finset.univ : Finset ι).toList + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rcases hn with rfl | rfl <;> omega

/-- Under the condition of row 17, the sizes of the arguments of the flows of the words are
bounded. -/
theorem SlotsOn.bddAbove_wordSizes [Fintype ι] {c : Cut} (hs : SlotsOn P R E c) :
    BddAbove (wordSizes P R E) :=
  ⟨_, fun _ hn => hs.le_of_mem_wordSizes hn⟩

/-- **The largest size `m`** (Theorem "Slots"(2), Paper IV (Resources) at main 556a49f3,
Section 7.10): under the condition of row 17, when some index has a position on `R`, the sizes of
the arguments of the flows of the words have a largest one, `sSup (wordSizes P R E)`. -/
theorem SlotsOn.isGreatest_wordSizes [Fintype ι] {c : Cut} (hs : SlotsOn P R E c) {j : ι}
    (hj : HasPosition P R j) : IsGreatest (wordSizes P R E) (sSup (wordSizes P R E)) := by
  have hne : (wordSizes P R E).Nonempty :=
    ⟨nodes (E j).1, j, [], (E j).1, (E j).2, hj, fun _ h => absurd h List.not_mem_nil,
      flowOf_one E j, Or.inl rfl⟩
  exact ⟨Nat.sSup_mem hne hs.bddAbove_wordSizes, fun _ hn => le_csSup hs.bddAbove_wordSizes hn⟩

/-- A literal of a clause is at some position of the clause. -/
theorem exists_literalAt_of_mem {P : ι → Clause Symbol} {i : ι} {a : Literal Symbol}
    (h : Item.literal a ∈ P i) : ∃ k, literalAt P i k = some a := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h
  exact ⟨k, by simp [literalAt, hk]⟩

/-- In a one-symbol programme, the arguments on `R` are those of the flows of the indices with a
position, so a bound on these bounds `hgt`. -/
theorem OneSymbol.heightsAtMost_of_flows (hP : OneSymbol P R b E negAt posAt) {H : Nat}
    (h : ∀ i, HasPosition P R i → height (E i).1 ≤ H ∧ height (E i).2 ≤ H) :
    HeightsAtMost P R H := by
  intro i a ha hR
  obtain ⟨k, hk⟩ := exists_literalAt_of_mem ha
  have hpos : HasPosition P R i := ⟨k, a, hk, hR⟩
  rcases hP.only i k ⟨a, hk, hR⟩ with rfl | rfl
  · rw [hP.neg i hpos] at hk
    cases hk
    exact (h i hpos).1
  · rw [hP.pos i hpos] at hk
    cases hk
    exact (h i hpos).2

/-- **(H) gives `H_(m - 1)`** for a one-symbol programme with finitely many indices, when `m`
bounds the sizes of the arguments of the flows of its words: those arguments have at most
`(m - 1)/2` pairs, and Proposition "Route flows"(1) (`OneSymbol.connected_height_le`) bounds the
values by the pairs. -/
theorem OneSymbol.satisfiesHeight_pred_of_sizes [Fintype ι] (hP : OneSymbol P R b E negAt posAt)
    (hH : SatisfiesH P R) {m : Nat} (hm : m ∈ upperBounds (wordSizes P R E)) :
    SatisfiesHeight P R (m - 1) := by
  have hpairs : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → ∀ u u',
      FlowOf (pathOfWord E j js) u u' →
        (Unifiers.pairNodes u).length ≤ (m - 1) / 2 ∧
          (Unifiers.pairNodes u').length ≤ (m - 1) / 2 := by
    intro j js hj hjs u u' hf
    have h₁ : nodes u ≤ m := hm ⟨j, js, u, u', hj, hjs, hf, Or.inl rfl⟩
    have h₂ : nodes u' ≤ m := hm ⟨j, js, u, u', hj, hjs, hf, Or.inr rfl⟩
    rw [Unifiers.nodes_eq_pairs] at h₁ h₂
    omega
  have hgt' : hgt P R ≤ (m - 1) / 2 := hgt_le (hP.heightsAtMost_of_flows fun i hi => by
    obtain ⟨h₁, h₂⟩ := hpairs i [] hi (fun _ h => absurd h List.not_mem_nil) _ _ (flowOf_one E i)
    exact ⟨(Unifiers.height_le_pairs _).trans h₁, (Unifiers.height_le_pairs _).trans h₂⟩)
  refine satisfiesHeight_of_connected b fun Γ hΓ hc => ?_
  obtain ⟨σ, h₁, h₂, h₃⟩ := hP.connected_height_le hH (K := m - 1) (A := (m - 1) / 2)
    (fun j js hj hjs _ u u' hf => by
      have := hpairs j js hj hjs u u' hf
      omega)
    (fun j js hj hjs _ u u' hf => hpairs j js hj hjs u u' hf) hΓ hc
  have hd : max (hgt P R) (max (m - 1) (2 * ((m - 1) / 2))) ≤ m - 1 :=
    Nat.max_le.mpr ⟨hgt'.trans (Nat.div_le_self _ _), Nat.max_le.mpr ⟨Nat.le_refl _, by omega⟩⟩
  exact ⟨σ, h₁, h₂, fun o a ho hR => (h₃ o a ho hR).trans hd⟩

/-- **(H) is `H_(2m - 1)`** for a one-symbol programme with finitely many indices, when `m` bounds
the sizes of the arguments of the flows of its words (Paper IV (Resources) at main 556a49f3,
Theorem "Slots"(2), Section 7.10, with any such bound for the largest size). -/
theorem OneSymbol.satisfiesH_iff_of_sizes [Fintype ι] (hP : OneSymbol P R b E negAt posAt)
    {m : Nat} (hm : m ∈ upperBounds (wordSizes P R E)) :
    SatisfiesH P R ↔ SatisfiesHeight P R (2 * m - 1) :=
  ⟨fun hH => (hP.satisfiesHeight_pred_of_sizes hH hm).mono (by omega),
    SatisfiesHeight.satisfiesH⟩

/-- **Theorem "Slots"(2), (H) is `H_(2m - 1)`** (Paper IV (Resources) at main 556a49f3,
Section 7.10; rows 16 and 17 of Theorem 7.12): under the condition of row 17, a one-symbol
programme with finitely many indices satisfies (H) on `R` exactly when it satisfies `H_(2m - 1)`,
with `m = sSup (wordSizes P R E)` the largest size of an argument of the flow of a word
(`SlotsOn.isGreatest_wordSizes`). -/
theorem OneSymbol.slots_satisfiesH_iff [Fintype ι] (hP : OneSymbol P R b E negAt posAt)
    {c : Cut} (hs : SlotsOn P R E c) :
    SatisfiesH P R ↔ SatisfiesHeight P R (2 * sSup (wordSizes P R E) - 1) :=
  hP.satisfiesH_iff_of_sizes fun _ hn => le_csSup hs.bddAbove_wordSizes hn

variable [DecidableEq Symbol] [DecidableEq ι]

/-- **The check of (H)** for rows 16 and 17 at the cut `c`: `heightCheck` at the height
`2^(B + 1)`, with `B = slotsBound c E js₀` computed from the flows of the indices with a
position. -/
def slotsCheck (P : ι → Clause Symbol) (b : Symbol) (E : ι → Term Symbol × Term Symbol)
    (negAt : ι → Nat) (idx : List ι) (c : Cut) : Bool :=
  heightCheck P b E negAt idx (2 ^ (slotsBound c E (positionIndices P b E negAt idx) + 1))

/-- **The check of (H) is correct** (Theorem "Slots"(2), Paper IV (Resources) at main 556a49f3,
Section 7.10, the clause "whether it does is decidable"; rows 16 and 17 of Theorem 7.12): under
the condition of row 17 at `c`, a one-symbol programme with finitely many indices, listed in
`idx`, satisfies (H) on `R` exactly when `slotsCheck` passes. -/
theorem OneSymbol.slotsCheck_iff (hP : OneSymbol P R b E negAt posAt) {c : Cut}
    (hs : SlotsOn P R E c) {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    slotsCheck P b E negAt idx c = true ↔ SatisfiesH P R := by
  rw [slotsCheck, hP.heightCheck_iff hidx]
  refine ⟨SatisfiesHeight.satisfiesH, fun hH => ?_⟩
  let _ : Fintype ι := ⟨idx.toFinset, fun j => List.mem_toFinset.mpr (hidx j)⟩
  have hw := slots_word_heights_le (J := HasPosition P R) hs
    (js₀ := positionIndices P b E negAt idx) fun i hi => (hP.mem_positionIndices hidx).mpr hi
  have hgt' : hgt P R ≤ slotsBound c E (positionIndices P b E negAt idx) :=
    hgt_le (hP.heightsAtMost_of_flows fun i hi =>
      hw i [] hi (fun _ h => absurd h List.not_mem_nil) _ _ (flowOf_one E i))
  have hlt : slotsBound c E (positionIndices P b E negAt idx) + 1 <
      2 ^ (slotsBound c E (positionIndices P b E negAt idx) + 1) := Nat.lt_two_pow_self
  refine (hP.satisfiesHeight_of_route_heights hH fun j js hj hjs _ u u' hf =>
    hw j js hj hjs u u' hf).mono (Nat.max_le.mpr ⟨by omega, by omega⟩)

/-- **(H) is decidable** (Theorem "Slots"(2), Paper IV (Resources) at main 556a49f3,
Section 7.10; rows 16 and 17 of Theorem 7.12) for a one-symbol programme with finitely many
indices, listed in `idx`, under the condition of row 17 at `c`: by `slotsCheck`, through
`decidable_of_iff`. -/
def OneSymbol.decideSatisfiesHOfSlots (hP : OneSymbol P R b E negAt posAt) {c : Cut}
    (hs : SlotsOn P R E c) {idx : List ι} (hidx : ∀ j, j ∈ idx) : Decidable (SatisfiesH P R) :=
  decidable_of_iff _ (hP.slotsCheck_iff hs hidx)

end Slots

end Matchings
end Contraction
