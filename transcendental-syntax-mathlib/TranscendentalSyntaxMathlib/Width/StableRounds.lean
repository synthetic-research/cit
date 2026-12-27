import TranscendentalSyntaxMathlib.Width.Stable

/-!
# Rounds as stacks, and the rounds of uniform heights

Lemma A.33 (RES-117) of Paper IV (Resources), Appendix A.6, "Rounds as stacks", in both
directions, and Proposition 7.16 (RES-084), "Rounds", of Section 7.

* **Rounds as stacks** (`round_of_stackJoined`, `stackJoined_iff`): two places are related by
  `≡_k` exactly when they are joined in the `k`-graph from the empty stack. The direction from
  `≡_k` is `round_stackJoined` (`Width/StackRounds.lean`); the converse is proved here.
* **Values bound stacks** (`stackValue_iff_of_stackEdge`, `HasStackValue.length_le`,
  `stackJoined_of_values`): under a unifier `σ`, the vertex `(ξ, ω)` has the value `ξ[σ]|_ω`,
  when it exists; along every edge the values of the two ends both exist or both do not, and are
  equal. Under a unifier within height `k`, a vertex with a value has a stack of length at most
  `k`, so a path of any `K`-graph from a place at the empty stack lies in the `k`-graph.
* **Proposition 7.16** (`round_iff_related_of_hasGroundUnifier`,
  `stableAfter_of_satisfiesHeight`, `uniformHeight_iff_stableAfter`): under `H_k` on `R`, `≡_k` is
  `∼` on every matching and `P` is stable after `k` rounds; under (H), `P` satisfies `UH` exactly
  when it is stable after some number of rounds.

**The converse of Lemma A.33.** By induction on `k`. The `0`-graph has no child edges and its base
edges keep the empty stack. For `k + 1`, the relation `StackRel k` on vertices relates two
vertices at the empty stack when `≡_{k+1}` relates their places; a vertex `(x, c :: ω)`, whose
stack has the last step `c`, is *attached* to a place `w` when some pair `z` joined in the `k`-graph
from `(z, [])` to `(x, ω)` has its child `c` related to `w` by `≡_{k+1}`. Two vertices off the
empty stack are related when they have one last step and are joined in the `k`-graph without it,
or when they are attached to one place. Two attachments of one vertex give `≡_{k+1}`-related
places, by the induction hypothesis on the two pairs and their children `c`, so `StackRel k` is
an equivalence; every edge of the `(k + 1)`-graph lies in it, as edges change stacks only at
their first step, except the child edges at the empty stack, which attach the pair to its child.
So a path between two vertices at the empty stack gives `≡_{k+1}`. This is the paper's argument,
with excursions read as attachments.

**Under `H_k`, values bound every stack by `k`.** Let `σ` be a ground unifier of a matching `Γ`
under which every argument on `R` has height at most `k`. The value of `(ξ, ω)` is the subterm at
`ω` of `ξ[σ]`, for the term `ξ` at the place; a base edge joins two related places, whose terms
`σ` sends to one term (`Related.subst_eq`), or a place to itself; a child edge joins the child at
`ω` to the pair at `ω ++ [b]`, and the subterm of the pair at `ω ++ [b]` is that of its child at
`ω`. A value at `(ξ, ω)` lies at the address `ω ++ α` of the argument of `ξ`, substituted, for
`α` the address of the place, so `ω` has length at most the height of that argument, at most `k`.
Two related places are joined in the `K`-graph for some `K` (`related_iff_exists_round`,
`round_stackJoined`); the start has a value, so every vertex of the path has it, every stack has
length at most `k`, and every edge lies in the `k`-graph. The converse of Lemma A.33 then gives
`≡_k`. This holds on every matching with such a unifier, tree or not, so under `H_k` it reaches
every matching, and no lifting into a tree covering is needed.

**Readings.** Nodes are places, with the places of one variable of an instance joined from the
start, the shared variable nodes of the paper's unification. Stacks are stored with the last step
first, as addresses are: the paper's `ιω` is `ω ++ [ι]`. Proposition 7.16 is read for a finite set
of indices, with a symbol `z` to play the paper's `nil` in the direction from stability, which
goes through row 8 (`uniformHeight_of_stableAfter`).

Uses, from the core: `Clause`, `FiniteUnification.Solves`, `Literal.arg`, `Literal.symbol`,
`Occurrence.inst`, `ProtectedFork.height`, `slot`; `Interaction` with `equations` and `literal`;
`Term` with `pair`, `rename`, `subst` and `subst_pair`. From this package:
`Width/AddressAutomaton.lean` (`subtermAt_pair_append` and `subtermAt_subst`), `Width/Cells.lean`
(`HasGroundUnifier` and `Related.subst_eq`), `Width/Matchings.lean` (`IsMatching`, `SatisfiesH`,
`SatisfiesHeight` and `UniformHeight`), `Width/Rounds.lean` (`Children.mk`, `length_add_height_le`,
`Place`, `Place.child`, `Related`, `Related.base`, `related_iff_exists_round`, `related_places`,
`Round`, `round_equivalence`, `round_related`, `round_succ`, `StableAfter`, `subtermAt`; `TermAt`
with `child` and `unique`), `Width/Stable.lean` (`uniformHeight_of_stableAfter`) and
`Width/StackRounds.lean` (`round_stackJoined`; `StackEdge` with `base` and `child`). From Mathlib:
`Fintype`, `Relation.EqvGen`, `Relation.EqvGen.refl`, `Relation.EqvGen.rel`, `Relation.EqvGen.symm`
and `Relation.EqvGen.trans`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork FiniteUnification

universe u v

variable {ι : Type u} {Symbol : Type v} {P : ι → Clause Symbol} {R : Symbol → Prop}
  {Γ : TranscendentalSyntax.Interaction ι}

/-! ## The converse of Lemma A.33 -/

section Converse

/-- **The `0`-graph joins only `≡₀`-related places**: it has no child edges, and its base edges are
generators of `≡₀`. -/
theorem round_zero_of_stackJoined {u v : Place × List Bool}
    (h : Relation.EqvGen (StackEdge P R Γ 0) u v) : Round P R Γ 0 u.1 v.1 := by
  induction h with
  | rel _ _ h =>
    cases h with
    | base hb _ => exact .rel _ _ hb
    | child _ _ hω => exact absurd hω (Nat.not_lt_zero _)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

variable (P R Γ) in
/-- **A vertex attached to a place**: the vertex `(x, c :: ω)` is attached to `w` when a pair `z`,
joined in the `k`-graph from `(z, [])` to `(x, ω)`, has its child `c` related to `w` by `≡_{k+1}`.
-/
def Attached (k : Nat) (x : Place) (ω : List Bool) (c : Bool) (w : Place) : Prop :=
  ∃ z l r, TermAt P R Γ z (.pair l r) ∧ Relation.EqvGen (StackEdge P R Γ k) (z, []) (x, ω) ∧
    Round P R Γ (k + 1) (z.child c) w

/-- An attachment moves along `≡_{k+1}`. -/
theorem Attached.round {k : Nat} {x : Place} {ω : List Bool} {c : Bool} {w w' : Place}
    (h : Attached P R Γ k x ω c w) (h' : Round P R Γ (k + 1) w w') : Attached P R Γ k x ω c w' :=
  let ⟨z, l, r, hz, hJ, hR⟩ := h
  ⟨z, l, r, hz, hJ, (round_equivalence P R Γ _).trans hR h'⟩

/-- An attachment moves along the `k`-graph. -/
theorem Attached.joined {k : Nat} {x y : Place} {ω ν : List Bool} {c : Bool} {w : Place}
    (h : Attached P R Γ k x ω c w) (hJ : Relation.EqvGen (StackEdge P R Γ k) (x, ω) (y, ν)) :
    Attached P R Γ k y ν c w :=
  let ⟨z, l, r, hz, hJ', hR⟩ := h
  ⟨z, l, r, hz, .trans _ _ _ hJ' hJ, hR⟩

/-- **Two attachments of one vertex are `≡_{k+1}`-related**, when the `k`-graph joins only
`≡_k`-related places at the empty stack: the two pairs are `≡_k`-related, so their children `c`
are `≡_{k+1}`-related. -/
theorem Attached.unique {k : Nat}
    (ih : ∀ p q, Relation.EqvGen (StackEdge P R Γ k) (p, []) (q, []) → Round P R Γ k p q)
    {x : Place} {ω : List Bool} {c : Bool} {w w' : Place} (h : Attached P R Γ k x ω c w)
    (h' : Attached P R Γ k x ω c w') : Round P R Γ (k + 1) w w' := by
  obtain ⟨z, l, r, hz, hJ, hR⟩ := h
  obtain ⟨z', l', r', hz', hJ', hR'⟩ := h'
  have hc : Round P R Γ (k + 1) (z.child c) (z'.child c) :=
    .rel _ _ (Or.inr (.mk c (ih z z' (.trans _ _ _ hJ (.symm _ _ hJ'))) hz hz'))
  exact (round_equivalence P R Γ _).trans ((round_equivalence P R Γ _).symm hR)
    ((round_equivalence P R Γ _).trans hc hR')

variable (P R Γ) in
/-- **The relation of the `(k + 1)`-graph**: `≡_{k+1}` at the empty stack; a vertex off it and
a place at it, when the vertex is attached to the place; and two vertices off it with one last
step joined in the `k`-graph without it, or attached to one place. -/
def StackRel (k : Nat) : Place × List Bool → Place × List Bool → Prop
  | (x, []), (y, []) => Round P R Γ (k + 1) x y
  | (x, []), (y, c :: ν) => Attached P R Γ k y ν c x
  | (x, c :: ω), (y, []) => Attached P R Γ k x ω c y
  | (x, c :: ω), (y, c' :: ν) =>
    (c = c' ∧ Relation.EqvGen (StackEdge P R Γ k) (x, ω) (y, ν)) ∨
      ∃ w, Attached P R Γ k x ω c w ∧ Attached P R Γ k y ν c' w

/-- **`StackRel k` is an equivalence**, when the `k`-graph joins only `≡_k`-related places at the
empty stack. -/
theorem stackRel_equivalence {k : Nat}
    (ih : ∀ p q, Relation.EqvGen (StackEdge P R Γ k) (p, []) (q, []) → Round P R Γ k p q) :
    Equivalence (StackRel P R Γ k) := by
  have hR := round_equivalence P R Γ (k + 1)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, _ | ⟨c, ω⟩⟩
    · exact hR.refl x
    · exact Or.inl ⟨rfl, .refl _⟩
  · rintro ⟨x, _ | ⟨c, ω⟩⟩ ⟨y, _ | ⟨c', ν⟩⟩ h
    · exact hR.symm h
    · exact h
    · exact h
    · rcases h with ⟨rfl, hJ⟩ | ⟨w, h₁, h₂⟩
      · exact Or.inl ⟨rfl, .symm _ _ hJ⟩
      · exact Or.inr ⟨w, h₂, h₁⟩
  · rintro ⟨x, _ | ⟨c, ω⟩⟩ ⟨y, _ | ⟨c', ν⟩⟩ ⟨z, _ | ⟨c'', μ⟩⟩ h₁ h₂
    · exact hR.trans h₁ h₂
    · exact h₂.round (hR.symm h₁)
    · exact Attached.unique ih h₁ h₂
    · rcases h₂ with ⟨rfl, hJ⟩ | ⟨w, h₂, h₃⟩
      · exact h₁.joined hJ
      · exact h₃.round (Attached.unique ih h₂ h₁)
    · exact h₁.round h₂
    · exact Or.inr ⟨y, h₁, h₂⟩
    · rcases h₁ with ⟨rfl, hJ⟩ | ⟨w, h₁, h₃⟩
      · exact h₂.joined (.symm _ _ hJ)
      · exact h₁.round (Attached.unique ih h₃ h₂)
    · rcases h₁ with ⟨rfl, hJ⟩ | ⟨w, h₁, h₃⟩ <;> rcases h₂ with ⟨rfl, hJ'⟩ | ⟨w', h₄, h₅⟩
      · exact Or.inl ⟨rfl, .trans _ _ _ hJ hJ'⟩
      · exact Or.inr ⟨w', h₄.joined (.symm _ _ hJ), h₅⟩
      · exact Or.inr ⟨w, h₁, h₃.joined hJ'⟩
      · exact Or.inr ⟨w, h₁, h₅.round (Attached.unique ih h₄ h₃)⟩

/-- **The edges of the `(k + 1)`-graph lie in `StackRel k`.** -/
theorem stackRel_of_stackEdge {k : Nat} {u v : Place × List Bool}
    (h : StackEdge P R Γ (k + 1) u v) : StackRel P R Γ k u v := by
  cases h with
  | @base p q ω hb hω =>
    cases ω with
    | nil => exact .rel _ _ (Or.inl hb)
    | cons c ω =>
      exact Or.inl ⟨rfl, .rel _ _ (.base hb (by rw [List.length_cons] at hω; omega))⟩
  | @child p l r b ω hp hω =>
    cases ω with
    | nil => exact ⟨p, l, r, hp, .refl _, (round_equivalence P R Γ _).refl _⟩
    | cons c ω =>
      exact Or.inl ⟨rfl, .rel _ _ (.child b hp (by rw [List.length_cons] at hω; omega))⟩

/-- **Lemma A.33, the converse** (RES-117): two places joined in the `k`-graph from the empty
stack are related by `≡_k`. -/
theorem round_of_stackJoined :
    ∀ (k : Nat) {p q : Place}, Relation.EqvGen (StackEdge P R Γ k) (p, []) (q, []) →
      Round P R Γ k p q
  | 0, _, _, h => round_zero_of_stackJoined h
  | k + 1, p, q, h => by
    have ih := fun p q => @round_of_stackJoined k p q
    have he := stackRel_equivalence ih
    have hE : ∀ u v, Relation.EqvGen (StackEdge P R Γ (k + 1)) u v → StackRel P R Γ k u v := by
      intro u v h
      induction h with
      | rel _ _ h => exact stackRel_of_stackEdge h
      | refl => exact he.refl _
      | symm _ _ _ ih' => exact he.symm ih'
      | trans _ _ _ _ _ ih₁ ih₂ => exact he.trans ih₁ ih₂
    exact hE _ _ h

/-- **Rounds as stacks** (Lemma A.33, RES-117, of Paper IV, Appendix A.6): two places are related
by `≡_k` exactly when they are joined in the `k`-graph from the empty stack. -/
theorem stackJoined_iff (k : Nat) (p q : Place) :
    Relation.EqvGen (StackEdge P R Γ k) (p, []) (q, []) ↔ Round P R Γ k p q :=
  ⟨round_of_stackJoined k, round_stackJoined k⟩

end Converse

/-! ## Values bound stacks -/

section Values

variable (P R Γ) in
/-- **The value of a vertex** under `σ`: the subterm at its stack of the term at its place,
substituted by `σ`. -/
def HasStackValue (σ : Nat → Term Symbol) (u : Place × List Bool) (s : Term Symbol) : Prop :=
  ∃ t, TermAt P R Γ u.1 t ∧ subtermAt (t.subst σ) u.2 = some s

/-- **Edges keep values**: under a unifier of the equations of `Γ`, the two ends of an edge of the
`k`-graph have the same values. -/
theorem stackValue_iff_of_stackEdge {σ : Nat → Term Symbol} (hσ : Solves (Γ.equations P) σ)
    {k : Nat} {u v : Place × List Bool} (h : StackEdge P R Γ k u v) (s : Term Symbol) :
    HasStackValue P R Γ σ u s ↔ HasStackValue P R Γ σ v s := by
  cases h with
  | @base p q ω hb _ =>
    have hrel : Related P R Γ p q := .base hb
    rcases related_places hrel with rfl | ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩
    · rfl
    · have e := hrel.subst_eq hσ ht ht'
      constructor
      · rintro ⟨t₁, h₁, hs⟩
        rw [h₁.unique ht, e] at hs
        exact ⟨t', ht', hs⟩
      · rintro ⟨t₁, h₁, hs⟩
        rw [h₁.unique ht', ← e] at hs
        exact ⟨t, ht, hs⟩
  | @child p l r b ω hp _ =>
    constructor
    · rintro ⟨t, ht, hs⟩
      rw [ht.unique (hp.child b)] at hs
      refine ⟨_, hp, ?_⟩
      show subtermAt ((Term.pair l r).subst σ) (ω ++ [b]) = some s
      rw [Term.subst_pair, subtermAt_pair_append]
      cases b <;> exact hs
    · rintro ⟨t, ht, hs⟩
      rw [ht.unique hp] at hs
      change subtermAt ((Term.pair l r).subst σ) (ω ++ [b]) = some s at hs
      rw [Term.subst_pair, subtermAt_pair_append] at hs
      exact ⟨_, hp.child b, by cases b <;> exact hs⟩

/-- **A value bounds the stack**: under a substitution within height `d` on the arguments on `R`,
a vertex with a value has a stack of length at most `d`. -/
theorem HasStackValue.length_le {σ : Nat → Term Symbol} {d : Nat}
    (hh : ∀ o a, Γ.literal P o = some a → R a.symbol →
      height ((a.arg.rename (slot o.inst)).subst σ) ≤ d)
    {u : Place × List Bool} {s : Term Symbol} (h : HasStackValue P R Γ σ u s) : u.2.length ≤ d := by
  obtain ⟨t, ⟨a, ha, hR, ht⟩, hs⟩ := h
  have h₁ := length_add_height_le hs
  have h₂ := length_add_height_le (subtermAt_subst σ ht)
  have h₃ := hh _ a ha hR
  omega

/-- **Paths from a value stay within `d`**: under a unifier within height `d` on the arguments on
`R`, the ends of a path of any `K`-graph have the same values, and when the first has a value,
the path lies in the `d`-graph. -/
theorem stackJoined_of_values {σ : Nat → Term Symbol} (hσ : Solves (Γ.equations P) σ) {d : Nat}
    (hh : ∀ o a, Γ.literal P o = some a → R a.symbol →
      height ((a.arg.rename (slot o.inst)).subst σ) ≤ d)
    {K : Nat} {u v : Place × List Bool} (h : Relation.EqvGen (StackEdge P R Γ K) u v) :
    (∀ s, HasStackValue P R Γ σ u s ↔ HasStackValue P R Γ σ v s) ∧
      ((∃ s, HasStackValue P R Γ σ u s) → Relation.EqvGen (StackEdge P R Γ d) u v) := by
  induction h with
  | rel u v h =>
    refine ⟨stackValue_iff_of_stackEdge hσ h, fun ⟨s, hs⟩ => .rel _ _ ?_⟩
    have hv := (stackValue_iff_of_stackEdge hσ h s).mp hs
    cases h with
    | base hb _ => exact .base hb (hs.length_le hh)
    | child b hp _ =>
      have := hv.length_le hh
      simp only [List.length_append, List.length_singleton] at this
      exact .child b hp (by omega)
  | refl => exact ⟨fun _ => Iff.rfl, fun _ => .refl _⟩
  | symm _ _ _ ih =>
    refine ⟨fun s => (ih.1 s).symm, fun ⟨s, hs⟩ => .symm _ _ (ih.2 ⟨s, (ih.1 s).mpr hs⟩)⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    refine ⟨fun s => (ih₁.1 s).trans (ih₂.1 s), fun ⟨s, hs⟩ => .trans _ _ _ (ih₁.2 ⟨s, hs⟩)
      (ih₂.2 ⟨s, (ih₁.1 s).mp hs⟩)⟩

end Values

/-! ## Proposition 7.16 -/

section Rounds

/-- **Under a ground unifier within height `d`, `≡_d` is `∼`** (proof of Proposition 7.16): two
related places are joined in the `K`-graph for some `K`, within the `d`-graph as values bound
stacks, so they are related by `≡_d`. -/
theorem round_iff_related_of_hasGroundUnifier {d : Nat} (h : HasGroundUnifier P R Γ d)
    (p q : Place) : Round P R Γ d p q ↔ Related P R Γ p q := by
  refine ⟨round_related d, fun hpq => ?_⟩
  obtain ⟨σ, hσ, -, hh⟩ := h
  rcases related_places hpq with rfl | ⟨⟨t, ht⟩, -⟩
  · exact (round_equivalence P R Γ d).refl p
  · obtain ⟨K, hK⟩ := related_iff_exists_round.mp hpq
    exact round_of_stackJoined d
      ((stackJoined_of_values hσ hh (round_stackJoined K hK)).2 ⟨t.subst σ, t, ht, rfl⟩)

/-- **Proposition 7.16(1)** (RES-084, of Paper IV, Section 7): when `P` satisfies `H_k` on `R`,
`≡_k` is the relation `∼` of every matching, and `P` is stable after `k` rounds. -/
theorem stableAfter_of_satisfiesHeight {k : Nat} (h : SatisfiesHeight P R k) :
    (∀ Γ : TranscendentalSyntax.Interaction ι, IsMatching P R Γ →
      ∀ p q, Round P R Γ k p q ↔ Related P R Γ p q) ∧ StableAfter P R k := by
  have hM : ∀ Γ : TranscendentalSyntax.Interaction ι, IsMatching P R Γ →
      ∀ p q, Round P R Γ k p q ↔ Related P R Γ p q :=
    fun Γ hΓ => round_iff_related_of_hasGroundUnifier (h Γ hΓ)
  refine ⟨hM, fun Γ hΓ p q => ⟨fun h' => (hM Γ hΓ.1 p q).mpr (round_related _ h'),
    round_succ k⟩⟩

/-- **Proposition 7.16(2)** (RES-084, of Paper IV, Section 7): for a finite set of indices, when
`P` satisfies (H) on `R`, it satisfies `UH` exactly when it is stable after some number of
rounds. The direction from stability goes through row 8; the symbol `z` plays the paper's `nil`.
-/
theorem uniformHeight_iff_stableAfter [Fintype ι] (z : Symbol) (hH : SatisfiesH P R) :
    UniformHeight P R ↔ ∃ k, StableAfter P R k :=
  ⟨fun ⟨d, hd⟩ => ⟨d, (stableAfter_of_satisfiesHeight hd).2⟩,
    fun ⟨_, hk⟩ => uniformHeight_of_stableAfter z hk hH⟩

end Rounds

end Matchings
end Contraction
