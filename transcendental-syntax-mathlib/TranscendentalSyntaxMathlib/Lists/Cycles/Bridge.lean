import TranscendentalSyntaxMathlib.Algebra.Matrix.ProductTrace
import TranscendentalSyntaxMathlib.Lists.Cycles.Trace
import TranscendentalSyntax.Cycles.GroundWalks

/-!
# The bridge, for any finite set of terms that keeps every word

Theorem 5.5 (RES-048), "The bridge", of Paper IV (Resources) at main 34894def, for any finite
set `K` such that every rule has at most one step from each element of `K` into `K`, and every
solvable word has a closed walk in `K`. The elements of `K` are the terms `e g`, for `g` in a
finite type `X`, and the rule `R i = (t, t')` has the step `(g, g')` inside `K` when
`(e g, e g') = (t[θ], t'[θ])` for a substitution `θ` (`StepIn`). The paper's `K`, a finite set
of ground terms, is the case where `X` is `K` and `e` its inclusion, so that `e` is injective and
`|X| = |K|`; here the elements of `K` need not be ground, nor `e` injective.

As in the paper, `T_i` is the `0/1` matrix of the steps of the rule `i` inside `K`, with the
inputs as rows (`Trace.edgeMatrix (StepIn R e) i`), `T_ω = T_{i₁} ⋯ T_{iₙ}`, and
`Ω = ∑ w_i T_i` is the package's `Trace.adjacency (StepIn R e) w` (`Trace.adjacency_eq_sum`). A
closed walk of a word `ω` of length `n + 1` in `K` is a `Trace.Witness`. Then:

* `bridge_word`, the first sentence: `trace(T_ω)` is the number of closed walks of `ω` in `K`
  (`Trace.trace_edgeMatrix_prod`), at most `|K|` (`Trace.card_witness_le`, since a closed walk
  is determined by its first element), and positive exactly when `ω` is solvable
  (`card_witness_pos_iff`). A closed walk in `K` solves the local equations of `ω`
  (`localSolves_of_witness`, by the core's `localSolves_of_closedWalk`), the choice of `K` gives
  the converse, and the local equations have a solution exactly when `ω` is solvable, by the
  core's `solvable_iff_local`;
* `bridge_trace_bounds`, the display: with weights in `[0, ∞)`, the weighted mass of the solvable
  words of length `n + 1` (`tupleMass`) is at most `trace(Ω^(n+1))`, which is at most `|K|` times
  it. It is the case of `trace_bounds_of_witness`, for any relations that are partial maps on a
  finite set and whose closed walks detect the solvable words.
* `bridge_finite_iff_spectralRadius`, the equivalence of Theorem 5.6 (RES-049), "Finiteness",
  for the same `K`: for a family of rules of degree `1`, `m(1) < ∞` exactly when `ρ(Ω) < 1`. It
  is the case of `valueAtOne_hide_finite_iff_spectralRadius_of_witness`.

The display is the paper's at `N = n + 1 ≥ 1`, since `tupleMass R weight n` is `N a_N`. By its
definition, it is the sum of the weights of the solvable words of length `N`, which
`tupleMass_eq_wordSum` writes as a sum over the accepted words of length `N` (`wordsOfLength`), and
by Proposition 5.2(3) (`coeff_augmented_wordSum`), `a_N` is that sum divided by `N`. For balanced
rules, the set of Lemma 5.4 is such a `K`.

Uses, from the core: `Term` with `var` and `subst`; `CyclicWord.LocalSolves`,
`CyclicWord.interaction`, `CyclicWord.programme`, `Interaction.Solvable`,
`CyclicWord.solvable_iff_local`, `CyclicWord.localSolves_of_closedWalk`. From this package:
`Trace.Witness`, `Trace.adjacency`, `Trace.edgeMatrix`, `Trace.trace_edgeMatrix_prod`,
`Trace.card_witness_le`, `tupleMass`, `trace_bounds_of_witness`; `Family` with `clause`, `degree`,
`weight` and `programme`, `hide`, `seriesAugmentation`, `valueAtOne`,
`valueAtOne_hide_finite_iff_spectralRadius_of_witness`.
-/

namespace Contraction
namespace CyclicWord

open TranscendentalSyntax

universe u v w
variable {ι : Type u} {Symbol : Type v} {X : Type w}

/-- The steps of the rule `R i = (t, t')` inside `K`, whose elements are the terms `e g`: the
pairs `(g, g')` with `(e g, e g') = (t[θ], t'[θ])` for a substitution `θ`. -/
def StepIn (R : ι → Term Symbol × Term Symbol) (e : X → Term Symbol) (i : ι) (g g' : X) :
    Prop :=
  ∃ θ : Nat → Term Symbol, (R i).1.subst θ = e g ∧ (R i).2.subst θ = e g'

/-- A closed walk of a word in `K` gives a solution of the local equations of the word: the
core's `localSolves_of_closedWalk`, for the walk of the terms `e g`. -/
theorem localSolves_of_witness (R : ι → Term Symbol × Term Symbol) (e : X → Term Symbol)
    {n : Nat} {w : Fin (n + 1) → ι} (q : Trace.Witness (StepIn R e) w) :
    ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ := by
  refine TranscendentalSyntax.CyclicWord.localSolves_of_closedWalk
    (g := fun j => if hj : j < n + 1 then e (q.val ⟨j, hj⟩) else .var 0) fun j hj i hi => ?_
  rw [List.length_ofFn] at hj ⊢
  rw [List.getElem?_ofFn, dite_eq_left hj] at hi
  obtain rfl := Option.some.inj hi
  have hk : (j + 1) % (n + 1) < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
  rw [dite_eq_left hj, dite_eq_left hk]
  exact q.property ⟨j, hj⟩

/-- **Theorem 5.5 (RES-048)**, positivity: when every solvable word has a closed walk in `K`, a
word has a closed walk in `K` exactly when it is solvable, that is, when its local equations
have a solution. -/
theorem card_witness_pos_iff [Finite X] (R : ι → Term Symbol × Term Symbol)
    (e : X → Term Symbol) {n : Nat} (w : Fin (n + 1) → ι)
    (hK : (∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ) →
      Nonempty (Trace.Witness (StepIn R e) w)) :
    0 < Nat.card (Trace.Witness (StepIn R e) w) ↔
      ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ := by
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨q⟩, _⟩
    exact localSolves_of_witness R e q
  · intro hs
    exact ⟨hK hs, inferInstance⟩

/-- **Theorem 5.5 (RES-048)**, its first sentence. Let `T_i` be the `0/1` matrix of the steps of
the rule `i` inside `K` (`Trace.edgeMatrix (StepIn R e) i`) and `T_ω = T_{i₁} ⋯ T_{iₙ}`. When
every rule has at most one step from each element of `K` into `K`, and every solvable word has a
closed walk in `K`, `trace(T_ω)` is the number of closed walks of `ω` in `K`, a natural number at
most `|K|`, and positive exactly when `ω` is solvable. -/
theorem bridge_word [Fintype X] [DecidableEq X] {k : Type*} [CommSemiring k] (p : Symbol)
    (R : ι → Term Symbol × Term Symbol) (e : X → Term Symbol)
    (hf : ∀ i g g₁ g₂, StepIn R e i g g₁ → StepIn R e i g g₂ → g₁ = g₂) {n : Nat}
    (w : Fin (n + 1) → ι)
    (hK : (TranscendentalSyntax.CyclicWord.interaction (List.ofFn w)).Solvable
        (TranscendentalSyntax.CyclicWord.programme p R) →
      Nonempty (Trace.Witness (StepIn R e) w)) :
    Matrix.trace (List.ofFn fun j => (Trace.edgeMatrix (StepIn R e) (w j) : Matrix X X k)).prod =
        (Nat.card (Trace.Witness (StepIn R e) w) : k) ∧
      Nat.card (Trace.Witness (StepIn R e) w) ≤ Nat.card X ∧
      (0 < Nat.card (Trace.Witness (StepIn R e) w) ↔
        (TranscendentalSyntax.CyclicWord.interaction (List.ofFn w)).Solvable
          (TranscendentalSyntax.CyclicWord.programme p R)) := by
  rw [TranscendentalSyntax.CyclicWord.solvable_iff_local p R] at hK ⊢
  exact ⟨Trace.trace_edgeMatrix_prod (StepIn R e) w, Trace.card_witness_le (StepIn R e) hf w,
    card_witness_pos_iff R e w hK⟩

/-- **Theorem 5.5 (RES-048)**, the trace bounds: with weights in `[0, ∞)`, when every rule has at
most one step from each element of `K` into `K` and every solvable word has a closed walk in `K`,
the weighted mass of the solvable words of length `n + 1` is at most `trace(Ω^(n+1))`, which is
at most `|K|` times it. -/
theorem bridge_trace_bounds [Fintype ι] [Fintype X] [DecidableEq X] (p : Symbol)
    (R : ι → Term Symbol × Term Symbol) (e : X → Term Symbol) (weight : ι → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (n : Nat)
    (hf : ∀ i g g₁ g₂, StepIn R e i g g₁ → StepIn R e i g g₂ → g₁ = g₂)
    (hK : ∀ w : Fin (n + 1) → ι,
      (TranscendentalSyntax.CyclicWord.interaction (List.ofFn w)).Solvable
          (TranscendentalSyntax.CyclicWord.programme p R) →
        Nonempty (Trace.Witness (StepIn R e) w)) :
    tupleMass R weight n ≤ Matrix.trace (Trace.adjacency (StepIn R e) weight ^ (n + 1)) ∧
      Matrix.trace (Trace.adjacency (StepIn R e) weight ^ (n + 1)) ≤
        (Nat.card X : ℝ) * tupleMass R weight n :=
  trace_bounds_of_witness R (StepIn R e) weight hw n hf fun w =>
    ⟨fun ⟨q⟩ => localSolves_of_witness R e q,
      fun hs => hK w ((TranscendentalSyntax.CyclicWord.solvable_iff_local p R _).2 hs)⟩

/-- **Theorem 5.6 (RES-049)**, the equivalence: for a family of rules of degree `1` with weights
in `[0, ∞)`, when every rule has at most one step from each element of `K` into `K` and every
solvable word has a closed walk in `K`, `m(1) < ∞` exactly when the spectral radius of `Ω`, taken
complex, is less than `1`. -/
theorem bridge_finite_iff_spectralRadius [Fintype ι] [Fintype X]
    (P : Family ℝ Symbol ι) (A : Set Symbol) (p : Symbol) (R : ι → Term Symbol × Term Symbol)
    (hp : p ∈ A) (hP : P.clause = TranscendentalSyntax.CyclicWord.programme p R)
    (hd : ∀ i, P.degree i = 1) (hw : ∀ i, 0 ≤ P.weight i) (e : X → Term Symbol)
    (hf : ∀ i g g₁ g₂, StepIn R e i g g₁ → StepIn R e i g g₂ → g₁ = g₂)
    (hK : ∀ n, ∀ w : Fin (n + 1) → ι,
      (TranscendentalSyntax.CyclicWord.interaction (List.ofFn w)).Solvable
          (TranscendentalSyntax.CyclicWord.programme p R) →
        Nonempty (Trace.Witness (StepIn R e) w)) :
    valueAtOne (seriesAugmentation (hide ℝ A P.programme)) < ⊤ ↔
      spectralRadius ℂ ((Trace.adjacency (StepIn R e) P.weight).map Complex.ofRealHom) < 1 :=
  valueAtOne_hide_finite_iff_spectralRadius_of_witness P A p R hp hP hd hw (StepIn R e) hf
    fun n w => ⟨fun ⟨q⟩ => localSolves_of_witness R e q,
      fun hs => hK n w ((TranscendentalSyntax.CyclicWord.solvable_iff_local p R _).2 hs)⟩

end CyclicWord
end Contraction
