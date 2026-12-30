import TranscendentalSyntax.Cycles.Words
import TranscendentalSyntax.Interactions.Grounding

/-!
# Closed walks of words through ground terms

Proposition 5.2 (RES-045), "Cycles and words", of Paper IV (Resources) at main 34894def, part
(2): a word is solvable exactly when it has a closed walk (`solvable_iff_closedWalk`), and the
rotations of a solvable word are solvable (`solvable_rotation`). The rules may be balanced or
not, there may be any number of indices, and the set of symbols is any.

As in the paper, a *step* of a rule `(t, t')` is a pair of ground terms `(t[θ], t'[θ])`
(`GroundStep`), and a *closed walk* of a word `i₁ ⋯ iₙ` is a sequence of ground terms
`g₀, …, gₙ = g₀` such that each `(g_{k-1}, g_k)` is a step of the rule `i_k` (`ClosedWalk`, with
the positions counted from `0` and read modulo `n`). A term is ground when every substitution
leaves it unchanged (`GroundSemantics.GroundTerm`).

The core proves part (2) with walks through terms that need not be ground: a word is solvable
exactly when its local equations, with one substitution at each position, have a solution
(`solvable_iff_local`, `LocalSolves`). Sending the remaining variables of a solution to a symbol
`c`, the paper's `nil`, keeps it a solution (`localSolves_ground`), whose terms are then ground: a
closed walk (`closedWalk_of_localSolves`). Conversely, the substitutions of the steps of a closed
walk solve the local equations (`localSolves_of_closedWalk`), whether or not its terms are ground:
the lemma asks only for a substitution at each step. These two lemmas do for closed walks
what `Truncation.path_of_bounded` and `Truncation.local_of_path` (`Cycles/States.lean`) do for
closed paths through bounded states.

The first sentence of part (2) follows the appendix proof, through the local equations, which
carry its renaming apart of the instances. The second does not: the appendix rotates the closed
walk, while here the cycles of a word and of its rotation are isomorphic, by part (1)
(`isomorphic_iff_rotation`), and isomorphic interactions are solvable together
(`Interaction.Iso.solvable_iff`).

Uses, from the core: `Term` with `var`, `symbol`, `subst` and `subst_comp`; `Cycles/Words.lean`
(`LocalSolves`, `interaction`, `programme`, `solvable_iff_local`, `Preserves`,
`isomorphic_iff_rotation`); `Interaction.Solvable`, `Interaction.Iso.solvable_iff`;
`GroundSemantics.GroundTerm`, `constantSub`, `constant_ground`, `ground_term_subst`.
-/

namespace TranscendentalSyntax
namespace CyclicWord

open GroundSemantics

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- A *step* of the rule `R i = (t, t')`: a pair of ground terms `(t[θ], t'[θ])`. -/
def GroundStep (R : ι → Term Symbol × Term Symbol) (i : ι) (g g' : Term Symbol) : Prop :=
  GroundTerm g ∧ GroundTerm g' ∧
    ∃ θ : Nat → Term Symbol, (R i).1.subst θ = g ∧ (R i).2.subst θ = g'

/-- A *closed walk* of the word `w` of length `n`: ground terms `g 0, …, g (n - 1)` such that each
`(g j, g (j + 1))` is a step of the rule at the position `j`, the positions read modulo `n`. -/
def ClosedWalk (R : ι → Term Symbol × Term Symbol) (w : List ι) (g : Nat → Term Symbol) :
    Prop :=
  ∀ j < w.length, ∀ i : ι, w[j]? = some i → GroundStep R i (g j) (g ((j + 1) % w.length))

/-- Sending the remaining variables of a solution of the local equations of a word to the symbol
`c` gives a solution. -/
theorem localSolves_ground (c : Symbol) {R : ι → Term Symbol × Term Symbol} {w : List ι}
    {σ : Nat → Nat → Term Symbol} (hs : LocalSolves R w σ) :
    LocalSolves R w fun j x => (σ j x).subst (constantSub c) := by
  intro j hj i k hi hk
  have h := congrArg (Term.subst (constantSub c)) (hs j hj i k hi hk)
  simpa only [Term.subst_comp] using h

/-- A solution of the local equations of a word gives a closed walk, through the ground terms
that it gives once its remaining variables are sent to the symbol `c`. -/
theorem closedWalk_of_localSolves (c : Symbol) {R : ι → Term Symbol × Term Symbol}
    {w : List ι} {σ : Nat → Nat → Term Symbol} (hs : LocalSolves R w σ) :
    ∃ g, ClosedWalk R w g := by
  let τ : Nat → Nat → Term Symbol := fun j x => (σ j x).subst (constantSub c)
  have ht : LocalSolves R w τ := localSolves_ground c hs
  have hτ : ∀ j x, GroundTerm (τ j x) := fun j x =>
    ground_term_subst (constantSub c) (constant_ground c) (σ j x)
  let g : Nat → Term Symbol := fun j =>
    if hj : j < w.length then (R w[j]).1.subst (τ j) else .symbol c
  have hg : ∀ j i, w[j]? = some i → g j = (R i).1.subst (τ j) := by
    intro j i hi
    have hj := (List.getElem?_eq_some_iff.mp hi).1
    have he : w[j] = i :=
      Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hi)
    simp [g, hj, he]
  refine ⟨g, ?_⟩
  intro j hj i hi
  have hk' : (j + 1) % w.length < w.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hj)
  let k := w[(j + 1) % w.length]
  have hk : w[(j + 1) % w.length]? = some k := List.getElem?_eq_getElem hk'
  refine ⟨?_, ?_, τ j, (hg j i hi).symm, (ht j hj i k hi hk).trans (hg _ k hk).symm⟩
  · rw [hg j i hi]
    exact ground_term_subst (τ j) (hτ j) _
  · rw [hg _ k hk]
    exact ground_term_subst _ (hτ _) _

/-- The substitutions of the steps of a closed walk of a word solve its local equations. The
terms of the walk need not be ground: each step `(g j, g (j + 1))` of the rule at the position `j`
only needs a substitution that sends the input of the rule to `g j` and its output to
`g (j + 1)`, the positions read modulo the length of the word. -/
theorem localSolves_of_closedWalk {R : ι → Term Symbol × Term Symbol} {w : List ι}
    {g : Nat → Term Symbol}
    (h : ∀ j < w.length, ∀ i : ι, w[j]? = some i → ∃ θ : Nat → Term Symbol,
      (R i).1.subst θ = g j ∧ (R i).2.subst θ = g ((j + 1) % w.length)) :
    ∃ σ, LocalSolves R w σ := by
  have hex : ∀ j : Nat, ∃ τ : Nat → Term Symbol, ∀ i : ι, w[j]? = some i →
      (R i).1.subst τ = g j ∧ (R i).2.subst τ = g ((j + 1) % w.length) := by
    intro j
    by_cases hj : j < w.length
    · let i := w[j]
      have hi : w[j]? = some i := List.getElem?_eq_getElem hj
      obtain ⟨τ, h₁, h₂⟩ := h j hj i hi
      refine ⟨τ, ?_⟩
      intro k hk
      have he : k = i := Option.some.inj (hk.symm.trans hi)
      subst k
      exact ⟨h₁, h₂⟩
    · refine ⟨Term.var, ?_⟩
      intro i hi
      exact False.elim (hj (List.getElem?_eq_some_iff.mp hi).1)
  refine ⟨fun j => Classical.choose (hex j), ?_⟩
  intro j _ i k hi hk
  exact ((Classical.choose_spec (hex j)) i hi).2.trans
    ((Classical.choose_spec (hex ((j + 1) % w.length))) k hk).1.symm

/-- **Proposition 5.2(2) (RES-045)**, its first sentence: a word is solvable exactly when it has
a closed walk. Any symbol grounds the walk, the paper's `nil` among them; the proof uses `p`. -/
theorem solvable_iff_closedWalk (p : Symbol) (P : ι → Term Symbol × Term Symbol)
    (w : List ι) :
    (interaction w).Solvable (programme p P) ↔ ∃ g, ClosedWalk P w g := by
  rw [solvable_iff_local p P w]
  constructor
  · rintro ⟨σ, hs⟩
    exact closedWalk_of_localSolves p hs
  · rintro ⟨g, hg⟩
    exact localSolves_of_closedWalk fun j hj i hi => (hg j hj i hi).2.2

/-- **Proposition 5.2(2) (RES-045)**, its second sentence: the rotations of a solvable word are
solvable. Here `z` is the rotation of the word `w` of length `n` by `k < n`: the letter of `w` at
the position `j` is the letter of `z` at the position `(j + k) mod n`. The two words are solvable
together. -/
theorem solvable_rotation (p : Symbol) (P : ι → Term Symbol × Term Symbol) {w z : List ι}
    (hl : w.length = z.length) {k : Nat} (hk : k < w.length) (hp : Preserves w z k) :
    (interaction w).Solvable (programme p P) ↔ (interaction z).Solvable (programme p P) := by
  obtain ⟨e⟩ := (isomorphic_iff_rotation w z (Nat.zero_lt_of_lt hk)).mpr ⟨hl, k, hk, hp⟩
  exact e.solvable_iff (programme p P)

end CyclicWord
end TranscendentalSyntax
