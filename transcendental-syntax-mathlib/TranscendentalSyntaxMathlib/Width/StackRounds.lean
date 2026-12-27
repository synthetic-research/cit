import TranscendentalSyntaxMathlib.Width.Rounds

/-!
# Rounds as stacks

Lemma A.33, "Rounds as stacks" (RES-117), of Paper IV (Resources), Appendix A.6, "Rows 7 and 8:
marked contexts", in the direction that the proof of row 8 of Theorem 7.12 (RES-082) uses, and
the rounds of a programme that is stable after `k` rounds.

* **The `k`-graph** (`StackEdge`): its vertices are a place with a stack, an address read like the
  addresses of places, with the last step first, so that the paper's address `ιω` is `ω ++ [ι]`
  and its address `ωι` is `ι :: ω`. Its edges join the two places of a generator of `≡₀` at each
  stack of length at most `k`, and the child `b` of a pair at the stack `ω` with the pair at the
  stack `ω ++ [b]`, when `ω` has length less than `k`. The paper's vertices are nodes; here a node
  is a class of places that `SameNode` joins, and the generators of `≡₀` join them at every stack.
* **Rounds as stacks** (`round_stackJoined`): two places related by `≡_k` are joined in the
  `k`-graph from the empty stack. By induction on `k`: the children `b` of two `≡_k`-related pairs
  are joined by climbing from the first child to its pair at the stack `[b]`, following the path
  of the `k`-graph with `b` put at the end of every address (`StackEdge.shift`), here at the front
  of every stack, and descending from the second pair to its child.
* **Stability on tree matchings** (`StableAfter.round_eq_related`, `StableAfter.stackJoined`):
  when `P` is stable after `k` rounds, `≡_k` is `∼` on every tree matching, so two related places
  of a tree matching are joined in its `k`-graph from the empty stack. The paper shows `≡_k = ∼`
  on every matching, by lifting paths into a tree covering; the proof of row 8 needs it only on a
  tree matching, which it takes from Proposition 7.5(1).

The converse of the lemma, from the `k`-graph to `≡_k`, is `round_of_stackJoined` of
`Width/StableRounds.lean`.

Uses, from the core: `Clause`, `Interaction`, `Term` and `Term.pair`. From this package:
`Width/Matchings.lean` (`IsTreeMatching`) and `Width/Rounds.lean` (`Base`, `Place`, `Place.child`,
`Related`, `Round`, `round_eq_of_succ_eq`, `round_eventually_related`, `StableAfter` and `TermAt`).
From Mathlib: `le_max_left`, `le_max_right`, `Relation.EqvGen`, `Relation.EqvGen.refl`,
`Relation.EqvGen.rel`, `Relation.EqvGen.symm` and `Relation.EqvGen.trans`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## The `k`-graph -/

section Stacks

variable (P : ι → Clause Symbol) (R : Symbol → Prop) (Γ : TranscendentalSyntax.Interaction ι)

/-- **The edges of the `k`-graph** (Paper IV, Appendix A.6, row 8): the vertices are a place with
a stack, an address read with the last step first. The two places of a generator of `≡₀` are
joined at each stack of length at most `k`, and the child `b` of a pair at the stack `ω` is joined
to the pair at the stack `ω ++ [b]`, the paper's `bω`, when `ω` has length less than `k`. -/
inductive StackEdge (k : Nat) : Place × List Bool → Place × List Bool → Prop
  /-- The two places of a generator of `≡₀`, at a stack of length at most `k`. -/
  | base {p q : Place} {ω : List Bool} : Base P R Γ p q → ω.length ≤ k → StackEdge k (p, ω) (q, ω)
  /-- The child `b` of a pair at the stack `ω`, and the pair at the stack `ω ++ [b]`. -/
  | child {p : Place} {l r : Term Symbol} (b : Bool) {ω : List Bool} :
      TermAt P R Γ p (.pair l r) → ω.length < k → StackEdge k (p.child b, ω) (p, ω ++ [b])

variable {P R Γ}

/-- **An edge with a letter at the end of its addresses**: an edge of the `k`-graph, with the
letter `b` put at the end of the addresses of both of its ends, at the front of their stacks, is
an edge of the `(k + 1)`-graph. -/
theorem StackEdge.shift {k : Nat} (b : Bool) {u v : Place × List Bool}
    (h : StackEdge P R Γ k u v) : StackEdge P R Γ (k + 1) (u.1, b :: u.2) (v.1, b :: v.2) := by
  cases h with
  | base hb hω => exact .base hb (by dsimp only; rw [List.length_cons]; omega)
  | child c hp hω =>
    dsimp only
    rw [← List.cons_append]
    exact .child c hp (by rw [List.length_cons]; omega)

/-- **A path with a letter at the end of its addresses**: two vertices joined in the `k`-graph are
joined in the `(k + 1)`-graph with the letter `b` at the front of their stacks. -/
theorem StackEdge.eqvGen_shift {k : Nat} (b : Bool) {u v : Place × List Bool}
    (h : Relation.EqvGen (StackEdge P R Γ k) u v) :
    Relation.EqvGen (StackEdge P R Γ (k + 1)) (u.1, b :: u.2) (v.1, b :: v.2) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.shift b)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The places that `≡₀` relates are joined in every `k`-graph at the empty stack. -/
theorem StackEdge.eqvGen_of_base {k : Nat} {p q : Place}
    (h : Relation.EqvGen (Base P R Γ) p q) :
    Relation.EqvGen (StackEdge P R Γ k) (p, []) (q, []) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (.base h (Nat.zero_le k))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- **Rounds as stacks** (Lemma A.33, RES-117, of Paper IV, Appendix A.6, in the direction from
`≡_k` to the `k`-graph): two places related by `≡_k` are joined in the `k`-graph from the empty
stack. The children `b` of two `≡_k`-related pairs `p` and `q` are joined in the `(k + 1)`-graph:
climb from the child of `p` to `p` at the stack `[b]`, follow the path of the `k`-graph from `p` to
`q` with `b` at the end of every address, and descend from `q` to its child. -/
theorem round_stackJoined : ∀ (k : Nat) {p q : Place}, Round P R Γ k p q →
    Relation.EqvGen (StackEdge P R Γ k) (p, []) (q, [])
  | 0, _, _, h => StackEdge.eqvGen_of_base h
  | k + 1, _, _, h => by
    induction h with
    | rel _ _ h =>
      rcases h with hb | ⟨b, hpq, hp, hq⟩
      · exact .rel _ _ (.base hb (Nat.zero_le _))
      · have hs := StackEdge.eqvGen_shift b (round_stackJoined k hpq)
        exact .trans _ _ _ (.rel _ _ (.child b hp (Nat.succ_pos k)))
          (.trans _ _ _ hs (.symm _ _ (.rel _ _ (.child b hq (Nat.succ_pos k)))))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end Stacks

/-! ## Stability on tree matchings -/

section Stability

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}
  {k : Nat}

/-- **A programme stable after `k` rounds has `≡_k = ∼` on every tree matching**: `≡_{k+1}` equals
`≡_k` there, so every later round does (`round_eq_of_succ_eq`), and the rounds become `∼`
(`round_eventually_related`). -/
theorem StableAfter.round_eq_related (hS : StableAfter P R k) (hΓ : IsTreeMatching P R Γ) :
    Round P R Γ k = Related P R Γ := by
  have h : Round P R Γ (k + 1) = Round P R Γ k := by
    funext p q
    exact propext (hS Γ hΓ p q)
  obtain ⟨K, hK⟩ := round_eventually_related (P := P) (R := R) Γ
  rw [← round_eq_of_succ_eq h (max K k) (le_max_right K k), hK _ (le_max_left K k)]

/-- **Related places of a tree matching are joined in its `k`-graph** from the empty stack, when
`P` is stable after `k` rounds: by `StableAfter.round_eq_related` and Lemma A.33
(`round_stackJoined`). -/
theorem StableAfter.stackJoined (hS : StableAfter P R k) (hΓ : IsTreeMatching P R Γ)
    {p q : Place} (h : Related P R Γ p q) :
    Relation.EqvGen (StackEdge P R Γ k) (p, []) (q, []) :=
  round_stackJoined k (by rw [hS.round_eq_related hΓ]; exact h)

end Stability

end Matchings
end Contraction
