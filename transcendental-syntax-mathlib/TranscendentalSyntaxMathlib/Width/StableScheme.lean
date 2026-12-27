import TranscendentalSyntaxMathlib.Width.AddressAutomaton
import TranscendentalSyntaxMathlib.Width.MarkedChains
import TranscendentalSyntaxMathlib.Width.StepCycleDecision

/-!
# The scheme of row 8

The marking scheme of the proof of row 8 of Theorem 7.12 (RES-082) of Paper IV (Resources),
Appendix A.6, "Rows 7 and 8: marked contexts": "the marking scheme whose local vertices for an
index are the pairs `(ξ, ω)` of a node of its arguments on `R` and an address of length at most
`k`; whose local edges are the child edges, allowed in both directions with gain `0`, and the
strict edges; and whose link edges, on a pair of partners, join their two arguments at each
address of length at most `k`, allowed in both directions with gain `0`".

* **Stacks** (`stacksUpTo`, `stacksBelow`): the addresses of length at most `k`, of which there
  are `2^{k+1} - 1`, and those of length less than `k`. As for places, an address lists its steps
  with the last step first, so that the paper's `ιω` is `ω ++ [ι]`.
* **Nodes as keys** (`StackKey`, `keyOf`, `pairAddresses`): the node at the address `α` of the
  argument at the position `p` is the variable `y` when the argument holds `y` there, all of whose
  places are one node, and the place `(p, α)` otherwise. The pairs of a term have one address each
  (`mem_pairAddresses`, `length_pairAddresses`).
* **The scheme** (`childEdge`, `strictEdge`, `linkEdge`, `stableScheme`): the local vertices of an
  index are the nodes of its arguments on `R` with a stack of length at most `k`; its local edges
  join, for each pair of an argument and each side, the child at a stack `ω` of length less than
  `k` and the pair at `ω ++ [b]`, both ways with gain `0`, and lead from the pair to the child at
  the empty stack, one way with gain `1`; the link edges of a pair of positions join their two
  arguments at each stack of length at most `k`, both ways with gain `0`.
* **Placed edges** (`stableGain`, `placedEdge_gain`, `placedEdge_symm`): a placed edge gains `1`
  exactly when its two ends lie at one address with empty stacks, the strict edges, and `0`
  otherwise; a placed edge of gain `0` is placed in the other direction too. The ends of the local
  edges are local vertices (`localEdges_ends_stable`), and so are those of the link edges of
  positions on `R` (`linkEdges_ends_stable`).
* **Counts** (`length_linkEdges_stable`, `sum_edgeBound_linkEdges_stable`,
  `sum_edgeBound_localEdges_stable`): a pair of positions has `2^{k+1} - 1` link edges, of
  largest gain `0`; the local edges of an index have largest gains adding up to twice the number
  of pairs of its arguments on `R`.

Uses, from the core: `Clause`; `Term` with `pair`, `symbol` and `var`. From this package:
`Unification/UnifierHeight.lean` (`Unifiers.pairNodes`), `Width/AddressAutomaton.lean` (`addresses`,
`eq_nil_of_subtermAt_eq_some`, `mem_addresses` and `subtermAt_pair_append`),
`Width/AddressTrees.lean` (`AddressTree` with `down`, `label` and `up`, and
`tail_ne_self`), `Width/MarkedChains.lean`
(`AddressTree.PlacedEdge`), `Width/MarkedPaths.lean` (`edgeBound`), `Width/MarkedTrees.lean`
(`placeLink`, `placeLocal`, `placeSide`; `MarkingScheme` with `linkEdges`, `localEdges` and
`vertices`; `SchemeEdge` with `dst`, `pick` and `src`), `Width/Rounds.lean` (`Address`, `subtermAt`
and `subtermAt_cons_eq_some`), `Width/RouteFlows.lean` (`argAt` and `PositionOn`) and
`Width/StepCycleDecision.lean` (`mem_positionList` and `positionList`). From Mathlib:
`List.eq_nil_or_concat'`, `List.sum_eq_zero` and `LT.lt.le`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork

universe u v w
variable {ι : Type u} {Symbol : Type v}

/-! ## Stacks -/

/-- **The stacks of length at most `k`**: the empty stack and, for `k + 1`, each stack of length
at most `k` with a step in front. -/
def stacksUpTo : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => [] :: (stacksUpTo k).flatMap fun ω => [false :: ω, true :: ω]

/-- **The stacks of length less than `k`.** -/
def stacksBelow : Nat → List (List Bool)
  | 0 => []
  | k + 1 => stacksUpTo k

/-- The stacks of length at most `k` are the lists of length at most `k`. -/
theorem mem_stacksUpTo : ∀ {k : Nat} {ω : List Bool}, ω ∈ stacksUpTo k ↔ ω.length ≤ k
  | 0, ω => by
    simp only [stacksUpTo, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
  | k + 1, ω => by
    simp only [stacksUpTo, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (rfl | ⟨ω', hω', hω⟩)
      · exact Nat.zero_le _
      · have := mem_stacksUpTo.mp hω'
        simp only [List.not_mem_nil, or_false] at hω
        rcases hω with rfl | rfl <;> simp only [List.length_cons] <;> omega
    · intro h
      cases ω with
      | nil => exact Or.inl rfl
      | cons b ω' =>
        refine Or.inr ⟨ω', mem_stacksUpTo.mpr (by simp only [List.length_cons] at h; omega), ?_⟩
        cases b <;> simp

/-- The stacks of length less than `k` are the lists of length less than `k`. -/
theorem mem_stacksBelow {k : Nat} {ω : List Bool} : ω ∈ stacksBelow k ↔ ω.length < k := by
  cases k with
  | zero => simp [stacksBelow]
  | succ k => rw [stacksBelow, mem_stacksUpTo]; omega

/-- Each stack gives two stacks with a step in front. -/
theorem length_flatMap_steps : ∀ l : List (List Bool),
    (l.flatMap fun ω => [false :: ω, true :: ω]).length = 2 * l.length
  | [] => rfl
  | ω :: l => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
      length_flatMap_steps l]
    omega

/-- **There are `2^{k+1} - 1` stacks of length at most `k`.** -/
theorem length_stacksUpTo : ∀ k, (stacksUpTo k).length = 2 ^ (k + 1) - 1
  | 0 => rfl
  | k + 1 => by
    rw [stacksUpTo, List.length_cons, length_flatMap_steps, length_stacksUpTo k]
    have h := Nat.one_le_two_pow (n := k + 1)
    rw [Nat.pow_succ 2 (k + 1)]
    omega

/-! ## Nodes as keys -/

/-- **The addresses of the pairs of a term**, read from the place up to the root: the root of a
pair, then those of the pairs of its left child and of its right child, each ending with the
letter of its child. -/
def pairAddresses : Term Symbol → List Address
  | .pair l r =>
    [] :: ((pairAddresses l).map (· ++ [false]) ++ (pairAddresses r).map (· ++ [true]))
  | _ => []

/-- A term has one address for each of its pairs. -/
theorem length_pairAddresses :
    ∀ t : Term Symbol, (pairAddresses t).length = (Unifiers.pairNodes t).length
  | .var _ => rfl
  | .symbol _ => rfl
  | .pair l r => by
    simp only [pairAddresses, Unifiers.pairNodes, List.length_cons, List.length_append,
      List.length_map, length_pairAddresses l, length_pairAddresses r]

/-- **The addresses of the pairs of a term** are the addresses at which it has a pair. -/
theorem mem_pairAddresses : ∀ {t : Term Symbol} {α : Address},
    α ∈ pairAddresses t ↔ ∃ l r, subtermAt t α = some (.pair l r)
  | .var _, α => by
    simp only [pairAddresses, List.not_mem_nil, false_iff, not_exists]
    intro l r h
    have := eq_nil_of_subtermAt_eq_some rfl h
    subst this
    cases h
  | .symbol _, α => by
    simp only [pairAddresses, List.not_mem_nil, false_iff, not_exists]
    intro l r h
    have := eq_nil_of_subtermAt_eq_some rfl h
    subst this
    cases h
  | .pair l r, α => by
    simp only [pairAddresses, List.mem_cons, List.mem_append, List.mem_map]
    constructor
    · rintro (rfl | ⟨α', h, rfl⟩ | ⟨α', h, rfl⟩)
      · exact ⟨l, r, rfl⟩
      · rw [subtermAt_pair_append]
        exact mem_pairAddresses.mp h
      · rw [subtermAt_pair_append]
        exact mem_pairAddresses.mp h
    · rintro ⟨l', r', hu⟩
      rcases List.eq_nil_or_concat' α with rfl | ⟨α', b, rfl⟩
      · exact Or.inl rfl
      · rw [subtermAt_pair_append] at hu
        cases b
        · exact Or.inr (Or.inl ⟨α', mem_pairAddresses.mpr ⟨l', r', hu⟩, rfl⟩)
        · exact Or.inr (Or.inr ⟨α', mem_pairAddresses.mpr ⟨l', r', hu⟩, rfl⟩)

/-- **The key of a node**: a place `(p, α)` of the argument at the position `p`, or a variable,
whose places are one node. -/
abbrev StackKey := (Nat × Address) ⊕ Nat

/-- **A local vertex of row 8**: a node with a stack. -/
abbrev StackVertex := StackKey × List Bool

/-- **The key of the node at the address `α`** of the argument `t` at the position `p`: the
variable that `t` holds there, or the place `(p, α)`. -/
def keyOf (t : Term Symbol) (p : Nat) (α : Address) : StackKey :=
  match subtermAt t α with
  | some (.var y) => .inr y
  | _ => .inl (p, α)

/-- The key of a pair is its place. -/
theorem keyOf_of_pair {t l r : Term Symbol} {p : Nat} {α : Address}
    (h : subtermAt t α = some (.pair l r)) : keyOf t p α = .inl (p, α) := by
  unfold keyOf
  rw [h]

/-- The key of a variable is the variable. -/
theorem keyOf_of_var {t : Term Symbol} {p : Nat} {α : Address} {y : Nat}
    (h : subtermAt t α = some (.var y)) : keyOf t p α = .inr y := by
  unfold keyOf
  rw [h]

/-! ## The scheme -/

section Scheme

/-- **The child edge** of the side `b` of the pair at `α` of the argument `t` at `p`, at the
stack `ω`: from the child at `ω` to the pair at `ω ++ [b]`, both ways with gain `0`. -/
def childEdge (t : Term Symbol) (p : Nat) (α : Address) (b : Bool) (ω : List Bool) :
    SchemeEdge StackVertex :=
  ⟨(keyOf t p (b :: α), ω), (.inl (p, α), ω ++ [b]), some 0, some 0⟩

/-- **The strict edge** of the side `b` of the pair at `α` of the argument `t` at `p`: from the
pair to its child, at the empty stack, one way with gain `1`. -/
def strictEdge (t : Term Symbol) (p : Nat) (α : Address) (b : Bool) : SchemeEdge StackVertex :=
  ⟨(.inl (p, α), []), (keyOf t p (b :: α), []), some 1, none⟩

/-- **The link edge** at the stack `ω` of the arguments `t` at `p` and `t'` at `p'`: it joins
their roots at `ω`, both ways with gain `0`. -/
def linkEdge (t : Term Symbol) (p : Nat) (t' : Term Symbol) (p' : Nat) (ω : List Bool) :
    SchemeEdge (Bool × StackVertex) :=
  ⟨(false, (keyOf t p [], ω)), (true, (keyOf t' p' [], ω)), some 0, some 0⟩

/-- **The local edges of the argument `t` at the position `p`**: for each pair and side, the
strict edge and the child edges at the stacks of length less than `k`. -/
def argEdges (k : Nat) (t : Term Symbol) (p : Nat) : List (SchemeEdge StackVertex) :=
  (pairAddresses t).flatMap fun α => [false, true].flatMap fun b =>
    strictEdge t p α b :: (stacksBelow k).map (childEdge t p α b)

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (k : Nat)

/-- **The scheme of row 8** (Paper IV, Appendix A.6, row 8): the local vertices of an index are
its nodes on `R` with a stack of length at most `k`, its local edges the child edges and the
strict edges of its arguments on `R`, and the link edges of a pair of positions join their two
arguments at each stack of length at most `k`. -/
def stableScheme : MarkingScheme ι StackVertex where
  vertices j := (positionList P R j).flatMap fun p => (addresses (argAt P j p)).flatMap fun α =>
    (stacksUpTo k).map fun ω => (keyOf (argAt P j p) p α, ω)
  localEdges j := (positionList P R j).flatMap fun p => argEdges k (argAt P j p) p
  linkEdges j p j' p' := (stacksUpTo k).map (linkEdge (argAt P j p) p (argAt P j' p') p')

variable {P R k}

/-- **The local edges of row 8** are the strict edges and the child edges of the pairs of the
arguments on `R`. -/
theorem mem_localEdges_stable {j : ι} {e : SchemeEdge StackVertex} :
    e ∈ (stableScheme P R k).localEdges j ↔ ∃ p α b, PositionOn P R j p ∧
      α ∈ pairAddresses (argAt P j p) ∧ (e = strictEdge (argAt P j p) p α b ∨
        ∃ ω, ω.length < k ∧ e = childEdge (argAt P j p) p α b ω) := by
  simp only [stableScheme, argEdges, List.mem_flatMap, List.mem_cons, List.mem_map,
    mem_positionList, mem_stacksBelow]
  constructor
  · rintro ⟨p, hp, α, hα, b, -, he | ⟨ω, hω, rfl⟩⟩
    · exact ⟨p, α, b, hp, hα, Or.inl he⟩
    · exact ⟨p, α, b, hp, hα, Or.inr ⟨ω, hω, rfl⟩⟩
  · rintro ⟨p, α, b, hp, hα, he | ⟨ω, hω, rfl⟩⟩
    · exact ⟨p, hp, α, hα, b, by cases b <;> simp, Or.inl he⟩
    · exact ⟨p, hp, α, hα, b, by cases b <;> simp, Or.inr ⟨ω, hω, rfl⟩⟩

/-- The link edges of row 8 are the link edges at the stacks of length at most `k`. -/
theorem mem_linkEdges_stable {j j' : ι} {p p' : Nat} {e : SchemeEdge (Bool × StackVertex)} :
    e ∈ (stableScheme P R k).linkEdges j p j' p' ↔
      ∃ ω, ω.length ≤ k ∧ e = linkEdge (argAt P j p) p (argAt P j' p') p' ω := by
  simp only [stableScheme, List.mem_map, mem_stacksUpTo]
  exact ⟨fun ⟨ω, hω, he⟩ => ⟨ω, hω, he.symm⟩, fun ⟨ω, hω, he⟩ => ⟨ω, hω, he.symm⟩⟩

/-- The nodes of the arguments on `R`, with a stack of length at most `k`, are local vertices. -/
theorem mem_vertices_stable {j : ι} {p : Nat} {α : Address} {ω : List Bool}
    (hp : PositionOn P R j p) (hα : ∃ s, subtermAt (argAt P j p) α = some s) (hω : ω.length ≤ k) :
    (keyOf (argAt P j p) p α, ω) ∈ (stableScheme P R k).vertices j := by
  simp only [stableScheme, List.mem_flatMap, List.mem_map]
  exact ⟨p, mem_positionList.mpr hp, α, mem_addresses.mpr hα, ω, mem_stacksUpTo.mpr hω, rfl⟩

/-- **The ends of the local edges are local vertices.** -/
theorem localEdges_ends_stable {j : ι} {e : SchemeEdge StackVertex}
    (he : e ∈ (stableScheme P R k).localEdges j) :
    e.src ∈ (stableScheme P R k).vertices j ∧ e.dst ∈ (stableScheme P R k).vertices j := by
  obtain ⟨p, α, b, hp, hα, rfl | ⟨ω, hω, rfl⟩⟩ := mem_localEdges_stable.mp he
  · obtain ⟨l, r, hlr⟩ := mem_pairAddresses.mp hα
    refine ⟨?_, mem_vertices_stable hp ⟨_, subtermAt_cons_eq_some.mpr ⟨l, r, hlr, rfl⟩⟩
      (Nat.zero_le k)⟩
    show (Sum.inl (p, α), ([] : List Bool)) ∈ _
    rw [← keyOf_of_pair hlr]
    exact mem_vertices_stable hp ⟨_, hlr⟩ (Nat.zero_le k)
  · obtain ⟨l, r, hlr⟩ := mem_pairAddresses.mp hα
    refine ⟨mem_vertices_stable hp ⟨_, subtermAt_cons_eq_some.mpr ⟨l, r, hlr, rfl⟩⟩ hω.le, ?_⟩
    show (Sum.inl (p, α), ω ++ [b]) ∈ _
    rw [← keyOf_of_pair hlr]
    exact mem_vertices_stable hp ⟨_, hlr⟩ (by rw [List.length_append, List.length_singleton]; omega)

/-- **The ends of the link edges of two positions on `R` are local vertices**, of the index of
the first position on the side `false` and of the second on the side `true`. -/
theorem linkEdges_ends_stable {j j' : ι} {p p' : Nat} (hp : PositionOn P R j p)
    (hp' : PositionOn P R j' p') {e : SchemeEdge (Bool × StackVertex)}
    (he : e ∈ (stableScheme P R k).linkEdges j p j' p') :
    e.src = (false, e.src.2) ∧ e.dst = (true, e.dst.2) ∧
      e.src.2 ∈ (stableScheme P R k).vertices j ∧ e.dst.2 ∈ (stableScheme P R k).vertices j' := by
  obtain ⟨ω, hω, rfl⟩ := mem_linkEdges_stable.mp he
  exact ⟨rfl, rfl, mem_vertices_stable hp ⟨_, rfl⟩ hω, mem_vertices_stable hp' ⟨_, rfl⟩ hω⟩

/-- **A pair of positions has `2^{k+1} - 1` link edges.** -/
theorem length_linkEdges_stable (j : ι) (p : Nat) (j' : ι) (p' : Nat) :
    ((stableScheme P R k).linkEdges j p j' p').length = 2 ^ (k + 1) - 1 := by
  simp only [stableScheme, List.length_map, length_stacksUpTo]

/-- **The link edges have largest gain `0`.** -/
theorem sum_edgeBound_linkEdges_stable (j : ι) (p : Nat) (j' : ι) (p' : Nat) :
    (((stableScheme P R k).linkEdges j p j' p').map edgeBound).sum = 0 :=
  List.sum_eq_zero fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ω, -, rfl⟩ := mem_linkEdges_stable.mp he
    rfl

/-- The child edges of one side of a pair have largest gain `0`. -/
theorem sum_edgeBound_childEdges_stable (t : Term Symbol) (p : Nat) (α : Address) (b : Bool) :
    (((stacksBelow k).map (childEdge t p α b)).map edgeBound).sum = 0 :=
  List.sum_eq_zero fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ω, -, rfl⟩ := List.mem_map.mp he
    rfl

/-- The local edges of one argument have largest gains adding up to twice its pairs. -/
theorem sum_edgeBound_argEdges_stable (t : Term Symbol) (p : Nat) :
    ((argEdges k t p).map edgeBound).sum = 2 * (Unifiers.pairNodes t).length := by
  rw [← length_pairAddresses]
  unfold argEdges
  generalize pairAddresses t = l
  induction l with
  | nil => rfl
  | cons α l ih =>
    have h₁ : ∀ b, edgeBound (strictEdge t p α b) = 1 := fun b => rfl
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      List.map_cons, List.sum_append, List.sum_cons, h₁, sum_edgeBound_childEdges_stable,
      List.length_cons]
    omega

/-- **The local edges of an index have largest gains adding up to twice the pairs of its
arguments on `R`.** -/
theorem sum_edgeBound_localEdges_stable (j : ι) :
    (((stableScheme P R k).localEdges j).map edgeBound).sum =
      2 * ((positionList P R j).map fun p => (Unifiers.pairNodes (argAt P j p)).length).sum := by
  simp only [stableScheme]
  generalize positionList P R j = l
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, sum_edgeBound_argEdges_stable,
      List.map_cons, List.sum_cons]
    ring

end Scheme

/-! ## Placed edges -/

section Placed

variable {P : ι → Clause Symbol} {R : Symbol → Prop} [DecidablePred R] {k : Nat}
  {α : Type w} [DecidableEq α] {T : AddressTree ι α}

/-- **The gain of a placed edge of row 8, read from its ends**: `1` when they lie at one address
with empty stacks, and `0` otherwise. -/
def stableGain (u v : List α × StackVertex) : Int :=
  if u.1 = v.1 ∧ u.2.2 = [] ∧ v.2.2 = [] then 1 else 0

/-- **The gain of a placed edge of row 8 is read from its ends** (`stableGain`), and a placed edge
of gain `0` is placed in the other direction too. -/
theorem placedEdge_gain {E : (List α × StackVertex) × (List α × StackVertex) × Int}
    (h : T.PlacedEdge (stableScheme P R k) E) :
    E.2.2 = stableGain E.1 E.2.1 ∧
      (E.2.2 = 0 → T.PlacedEdge (stableScheme P R k) (E.2.1, E.1, 0)) := by
  rcases h with ⟨a, i, d, ha, ha₀, e, he, hE⟩ | ⟨a, i, d, ha, e, he, hE⟩
  · have hmem : e ∈ (stableScheme P R k).linkEdges (T.label a.tail) (T.down a) (T.label a)
        (T.up a) := List.mem_of_getElem? he
    obtain ⟨ω, -, rfl⟩ := mem_linkEdges_stable.mp hmem
    have hne := tail_ne_self ha₀
    cases d
    · simp only [SchemeEdge.pick, linkEdge, Option.map_some, Option.some.injEq] at hE
      subst hE
      refine ⟨by simp [stableGain, placeLink, placeSide, Ne.symm hne], fun _ => Or.inl
        ⟨a, i, true, ha, ha₀, _, he, rfl⟩⟩
    · simp only [SchemeEdge.pick, linkEdge, Option.map_some, Option.some.injEq] at hE
      subst hE
      refine ⟨by simp [stableGain, placeLink, placeSide, hne], fun _ => Or.inl
        ⟨a, i, false, ha, ha₀, _, he, rfl⟩⟩
  · obtain ⟨p, β, b, -, -, rfl | ⟨ω, -, rfl⟩⟩ := mem_localEdges_stable.mp (List.mem_of_getElem? he)
    · cases d
      · simp [SchemeEdge.pick, strictEdge] at hE
      · simp only [SchemeEdge.pick, strictEdge, Option.map_some, Option.some.injEq] at hE
        subst hE
        exact ⟨by simp [stableGain, placeLocal], fun h0 => absurd h0 (by simp [placeLocal])⟩
    · cases d
      · simp only [SchemeEdge.pick, childEdge, Option.map_some, Option.some.injEq] at hE
        subst hE
        exact ⟨by simp [stableGain, placeLocal], fun _ => Or.inr
          ⟨a, i, true, ha, _, he, rfl⟩⟩
      · simp only [SchemeEdge.pick, childEdge, Option.map_some, Option.some.injEq] at hE
        subst hE
        exact ⟨by simp [stableGain, placeLocal], fun _ => Or.inr
          ⟨a, i, false, ha, _, he, rfl⟩⟩

omit [DecidableEq α] in
/-- **A placed edge of row 8 of gain `0` is placed in the other direction too.** -/
theorem placedEdge_symm {u v : List α × StackVertex}
    (h : T.PlacedEdge (stableScheme P R k) (u, v, 0)) :
    T.PlacedEdge (stableScheme P R k) (v, u, 0) := by
  classical
  exact (placedEdge_gain h).2 rfl

end Placed

end Matchings
end Contraction
