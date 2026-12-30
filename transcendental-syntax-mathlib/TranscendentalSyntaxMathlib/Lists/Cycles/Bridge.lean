import TranscendentalSyntaxMathlib.Algebra.Matrix.ProductTrace
import TranscendentalSyntaxMathlib.Lists.Cycles.Trace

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
  (`Trace.trace_edgeMatrix_prod`), at most `|K|` (`card_witness_le`, since a closed walk is
  determined by its first element: `witness_root_injective`), and positive exactly when `ω` is
  solvable (`card_witness_pos_iff`). A closed walk in `K` solves the local equations of `ω`
  (`localSolves_of_witness`), the choice of `K` gives the converse, and the local equations have a
  solution exactly when `ω` is solvable, by the core's `solvable_iff_local`;
* `bridge_trace_bounds`, the display: with weights in `[0, ∞)`, the weighted mass of the solvable
  words of length `n + 1` (`tupleMass`) is at most `trace(Ω^(n+1))`, which is at most `|K|` times
  it, since `trace(Ω^(n+1))` is the sum, over the words of length `n + 1`, of their weights times
  their numbers of closed walks in `K` (`Trace.trace_indexed_card`).

The display is the paper's at `N = n + 1 ≥ 1`, since `tupleMass R weight n` is `N a_N`. By its
definition, it is the sum of the weights of the solvable words of length `N`, which
`tupleMass_eq_wordSum` writes as a sum over the accepted words of length `N` (`wordsOfLength`), and
by Proposition 5.2(3) (`coeff_augmented_wordSum`), `a_N` is that sum divided by `N`. For balanced
rules, the set of Lemma 5.4 is such a `K`; the second package proves this case for the ground terms
of bounded height over a finite list of symbols (`trace_groundPaths`, `tupleMass_trace_bounds`).

Uses, from the core: `Term` with `var` and `subst`; `CyclicWord.LocalSolves`,
`CyclicWord.interaction`, `CyclicWord.programme`, `Interaction.Solvable`,
`CyclicWord.solvable_iff_local`. From this package: `Trace.Witness`, `Trace.next`,
`Trace.adjacency`, `Trace.trace_indexed_card`, `Trace.edgeMatrix`, `Trace.trace_edgeMatrix_prod`,
`tupleMass`.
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

/-- The closed walks of a word in a finite set form a finite type. -/
instance finiteWitness [Finite X] (E : ι → X → X → Prop) {n : Nat} (w : Fin (n + 1) → ι) :
    Finite (Trace.Witness E w) := by
  unfold Trace.Witness
  infer_instance

/-- When every rule has at most one step from each element, a closed walk is determined by its
first element. -/
theorem witness_root_injective (E : ι → X → X → Prop)
    (hf : ∀ i g g₁ g₂, E i g g₁ → E i g g₂ → g₁ = g₂) {n : Nat} (w : Fin (n + 1) → ι) :
    Function.Injective fun q : Trace.Witness E w => q.val 0 := by
  intro q q' h0
  have hall : ∀ k (hk : k < n + 1), q.val ⟨k, hk⟩ = q'.val ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have e0 : (⟨0, hk⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
      rw [e0]
      exact h0
    | succ k ih =>
      intro hk
      have hk' : k < n + 1 := Nat.lt_of_succ_lt hk
      have hn : Trace.next (⟨k, hk'⟩ : Fin (n + 1)) = ⟨k + 1, hk⟩ := by
        apply Fin.ext
        simp [Trace.next, Nat.mod_eq_of_lt hk]
      have h₁ := q.property ⟨k, hk'⟩
      have h₂ := q'.property ⟨k, hk'⟩
      rw [hn] at h₁ h₂
      rw [ih hk'] at h₁
      exact hf _ _ _ _ h₁ h₂
  exact Subtype.ext (funext fun j => hall j.val j.isLt)

/-- **Theorem 5.5 (RES-048)**, the bound: when every rule has at most one step from each element
of `K` into `K`, a word has at most `|K|` closed walks in `K`. -/
theorem card_witness_le [Finite X] (E : ι → X → X → Prop)
    (hf : ∀ i g g₁ g₂, E i g g₁ → E i g g₂ → g₁ = g₂) {n : Nat} (w : Fin (n + 1) → ι) :
    Nat.card (Trace.Witness E w) ≤ Nat.card X :=
  Nat.card_le_card_of_injective _ (witness_root_injective E hf w)

/-- A closed walk of a word in `K` gives a solution of the local equations of the word. -/
theorem localSolves_of_witness (R : ι → Term Symbol × Term Symbol) (e : X → Term Symbol)
    {n : Nat} {w : Fin (n + 1) → ι} (q : Trace.Witness (StepIn R e) w) :
    ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ := by
  have hex : ∀ j : Fin (n + 1), ∃ θ : Nat → Term Symbol,
      (R (w j)).1.subst θ = e (q.val j) ∧ (R (w j)).2.subst θ = e (q.val (Trace.next j)) :=
    q.property
  choose θ hθ using hex
  refine ⟨fun j => if hj : j < n + 1 then θ ⟨j, hj⟩ else Term.var, ?_⟩
  intro j hj i k hi hk
  rw [List.length_ofFn] at hj hk ⊢
  have hk' : (j + 1) % (n + 1) < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
  rw [List.getElem?_ofFn, dite_eq_left hj] at hi
  rw [List.getElem?_ofFn, dite_eq_left hk'] at hk
  obtain rfl := Option.some.inj hi
  obtain rfl := Option.some.inj hk
  show (R (w ⟨j, hj⟩)).2.subst (if hj : j < n + 1 then θ ⟨j, hj⟩ else Term.var) =
    (R (w ⟨(j + 1) % (n + 1), hk'⟩)).1.subst
      (if hk : (j + 1) % (n + 1) < n + 1 then θ ⟨(j + 1) % (n + 1), hk⟩ else Term.var)
  rw [dite_eq_left hj, dite_eq_left hk', (hθ ⟨j, hj⟩).2, (hθ ⟨(j + 1) % (n + 1), hk'⟩).1]
  rfl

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
  exact ⟨Trace.trace_edgeMatrix_prod (StepIn R e) w, card_witness_le (StepIn R e) hf w,
    card_witness_pos_iff R e w hK⟩

/-- **Theorem 5.5 (RES-048)**, the trace bounds: with weights in `[0, ∞)`, when every rule has at
most one step from each element of `K` into `K` and every solvable word has a closed walk in `K`,
the weighted mass of the solvable words of length `n + 1` is at most `trace(Ω^(n+1))`, which is
at most `|K|` times it. -/
theorem bridge_trace_bounds [Fintype ι] [Fintype X] [DecidableEq X]
    (R : ι → Term Symbol × Term Symbol) (e : X → Term Symbol) (weight : ι → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (n : Nat)
    (hf : ∀ i g g₁ g₂, StepIn R e i g g₁ → StepIn R e i g g₂ → g₁ = g₂)
    (hK : ∀ w : Fin (n + 1) → ι,
      (∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ) →
        Nonempty (Trace.Witness (StepIn R e) w)) :
    tupleMass R weight n ≤ Matrix.trace (Trace.adjacency (StepIn R e) weight ^ (n + 1)) ∧
      Matrix.trace (Trace.adjacency (StepIn R e) weight ^ (n + 1)) ≤
        (Nat.card X : ℝ) * tupleMass R weight n := by
  classical
  rw [Trace.trace_indexed_card]
  unfold tupleMass
  rw [Finset.mul_sum]
  have hbounds : ∀ w : Fin (n + 1) → ι,
      let a : ℝ := if ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ
        then 1 else 0
      a ≤ (Nat.card (Trace.Witness (StepIn R e) w) : ℝ) ∧
        (Nat.card (Trace.Witness (StepIn R e) w) : ℝ) ≤ (Nat.card X : ℝ) * a := by
    intro w
    dsimp only
    have hle := card_witness_le (StepIn R e) hf w
    have hpos := card_witness_pos_iff R e w (hK w)
    by_cases hs : ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ
    · simp only [ite_eq_left hs, mul_one]
      exact ⟨by exact_mod_cast hpos.mpr hs, by exact_mod_cast hle⟩
    · simp only [ite_eq_right hs, mul_zero]
      have hz : Nat.card (Trace.Witness (StepIn R e) w) = 0 := by
        have h := mt hpos.mp hs
        omega
      simp [hz]
  constructor
  · refine Finset.sum_le_sum fun w _ => ?_
    exact mul_le_mul_of_nonneg_right (hbounds w).1
      (Finset.prod_nonneg fun j _ => hw (w j))
  · refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbounds w).2
      (Finset.prod_nonneg fun j _ => hw (w j))

end CyclicWord
end Contraction
