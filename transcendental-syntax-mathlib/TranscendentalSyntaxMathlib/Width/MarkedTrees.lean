import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import TranscendentalSyntaxMathlib.Width.AddressTrees

/-!
# Marked trees

The definitions of Section 7.5 ("Marked contexts") of Paper IV (Resources), before Lemma 7.10
"Marked contexts" (RES-080), on the address trees of `Width/AddressTrees.lean`, whose addresses list
their steps with the last step first, so that the parent of `x :: t` is `t` and the subtree at `a`
holds the addresses that end with `a`.

* **Marking schemes** (`MarkingScheme`, `SchemeEdge`): each index has a list of *local vertices*,
  copied in each of its instances, and a list of *local edges* between them; each ordered pair of
  positions `(r, r')`, here the index and the place of `r` and of `r'`, has a list of *link edges*,
  each between two local vertices of the index of `r` (side `false`) or of `r'` (side `true`), read
  on a link with the index of `r` on the side of `r`. Each edge has a gain for each allowed
  direction.
* **Markings** (`Marking`, `chosenEdges`): a marking chooses, on each edge, no direction (`none`),
  the direction from `src` to `dst` (`some true`) or the other one (`some false`); a direction that
  is not allowed chooses no edge. On an address tree it chooses on the local edges of each address
  and on the link edges of the link of each address to its parent, the address's *record*. The
  chosen edges are placed at the addresses (`placeLocal`, `placeLink`, `markedEdges`): a local edge
  of `a` joins two local vertices of `a`, and a link edge of `a` has its side `false` at the parent
  and its side `true` at `a`. The marking is valid (`MarkingValid`) when each record has one choice
  for each link edge, in an allowed direction when it chooses one, so that equal records are equal
  sets of chosen link edges with their directions, as in the paper; and at every local vertex at
  most one chosen edge leaves and at most one enters.
* **Degrees, sources, sinks and gain** (`degree`, `surplusAt`, `surplusCount`, `markedGain`): the
  number of chosen edges that leave (`false`) or enter (`true`) a local vertex `(a, v)`; a *source*
  has one more leaving than entering, a *sink* one more entering than leaving; the gain is the sum
  of the gains of the chosen edges. In a well-formed tree a local vertex meets the chosen local
  edges of its address, its record on the side `true` and the records of its children on the side
  `false` (`degree_eq`), and the gain is the sum, over the addresses, of the gains of their local
  edges and records (`markedGain_eq`): each link is counted with the address below it.
* **Profiles and repeats** (`profile`, `IsRepeat`): the profile of an address other than the root
  is its record, with the two positions of its link and their indices, and the numbers of sources
  and of sinks of its subtree (`subtreeAt`). A *repeat* is an address `g` other than the root and a
  strict descendant `x' :: (c₀ ++ g)` with one profile, the paper's `γ` above `γ'`. They have one
  key, link edges and chosen record edges (`IsRepeat.key`, `IsRepeat.pairEdges_eq`,
  `IsRepeat.recordAt_eq`), and their subtrees have the same numbers of sources and of sinks
  (`IsRepeat.surplusCount_eq`).

Uses, from this package: `Width/AddressTrees.lean` (`AddressTree` with `addresses`, `down`, `label`
and `up`). From Mathlib: `List.Nodup.filter`, `List.sum_toFinset`, `List.toFinset`,
`List.toFinset_filter`; `Finset` with `card`, `filter`, `filter_filter`, `sum_add_distrib`,
`sum_congr`, `sum_filter` and `sum_ite_eq'`.
-/

namespace Contraction
namespace Matchings

universe u w x

/-! ## Schemes and markings -/

/-- **An edge of a marking scheme**, between the ends `src` and `dst`, with the gain of each
allowed direction: `fwd` from `src` to `dst`, `bwd` from `dst` to `src`, and `none` when that
direction is not allowed. -/
structure SchemeEdge (E : Type x) where
  /-- One end. -/
  src : E
  /-- The other end. -/
  dst : E
  /-- The gain from `src` to `dst`, when that direction is allowed. -/
  fwd : Option Int
  /-- The gain from `dst` to `src`, when that direction is allowed. -/
  bwd : Option Int

/-- The edge `e` chosen in a direction, as a directed edge with its gain: `some true` from `src`
to `dst`, `some false` from `dst` to `src`; nothing when no direction, or a direction that is not
allowed, is chosen. -/
def SchemeEdge.pick {E : Type x} (e : SchemeEdge E) : Option Bool → Option (E × E × Int)
  | some true => e.fwd.map fun c => (e.src, e.dst, c)
  | some false => e.bwd.map fun c => (e.dst, e.src, c)
  | none => none

/-- **The chosen directed edges** of the choices `cs` on the edges `es`, matched in order. -/
def chosenEdges {E : Type x} (es : List (SchemeEdge E)) (cs : List (Option Bool)) :
    List (E × E × Int) :=
  (es.zip cs).filterMap fun p => p.1.pick p.2

/-- **A marking scheme** (Paper IV, Section 7.5): the local vertices and the local edges of each
index, and the link edges of each ordered pair of positions, given by the index and the place of
`r` and of `r'`; a link edge joins two local vertices, each of the index of `r` (side `false`) or
of `r'` (side `true`). -/
structure MarkingScheme (ι : Type u) (V : Type x) where
  /-- The local vertices of each index. -/
  vertices : ι → List V
  /-- The local edges of each index. -/
  localEdges : ι → List (SchemeEdge V)
  /-- The link edges of the ordered pair of the positions `(j, p)` and `(j', p')`. -/
  linkEdges : ι → Nat → ι → Nat → List (SchemeEdge (Bool × V))

/-- **A marking** of an address tree: the choices on the link edges of the link of each address
to its parent, its record, and on the local edges of each address. -/
structure Marking (α : Type w) where
  /-- The choices on the link edges of the link of each address to its parent. -/
  record : List α → List (Option Bool)
  /-- The choices on the local edges of each address. -/
  locals : List α → List (Option Bool)

/-! ## Counting along directed edges -/

section Counting

variable {E : Type x}

/-- The start (`false`) or the end (`true`) of a directed edge with its gain. -/
def endOf : Bool → E × E × Int → E
  | false, e => e.1
  | true, e => e.2.1

/-- **The number of the edges of `l` that leave `y`** (`s = false`) **or enter it** (`s = true`). -/
def countAt [DecidableEq E] (s : Bool) (l : List (E × E × Int)) (y : E) : Nat :=
  l.countP fun e => endOf s e = y

/-- **The gain** of a list of directed edges: the sum of their gains. -/
def gainOf (l : List (E × E × Int)) : Int := (l.map fun e => e.2.2).sum

/-- The gain of two lists of edges is the sum of their gains. -/
theorem gainOf_append (l l' : List (E × E × Int)) : gainOf (l ++ l') = gainOf l + gainOf l' := by
  simp [gainOf]

/-- The gain of the lists of a family, joined, is the sum of their gains. -/
theorem gainOf_flatMap {β : Type*} (l : List β) (f : β → List (E × E × Int)) :
    gainOf (l.flatMap f) = (l.map fun b => gainOf (f b)).sum := by
  induction l with
  | nil => simp [gainOf]
  | cons b l ih => simp [List.flatMap_cons, gainOf_append, ih]

variable [DecidableEq E]

/-- The edges of two lists that leave, or enter, a vertex are those of each list. -/
theorem countAt_append (s : Bool) (l l' : List (E × E × Int)) (y : E) :
    countAt s (l ++ l') y = countAt s l y + countAt s l' y := by
  simp [countAt]

/-- The edges of the lists of a family, joined, that leave, or enter, a vertex are those of
each list. -/
theorem countAt_flatMap {β : Type*} (s : Bool) (l : List β) (f : β → List (E × E × Int))
    (y : E) : countAt s (l.flatMap f) y = (l.map fun b => countAt s (f b) y).sum := by
  simp only [countAt, List.countP_flatMap]
  rfl

end Counting

/-! ## Placing chosen edges at addresses -/

section Placing

variable {α : Type w} {V : Type x}

/-- A side of a link placed at an address: the side `false` at `b`, the side `true` at `a`. -/
def placeSide (b a : List α) (y : Bool × V) : List α × V := (if y.1 then a else b, y.2)

/-- **A directed link edge placed** on a link with its side `false` at `b` and its side `true` at
`a`. -/
def placeLink (b a : List α) (e : (Bool × V) × (Bool × V) × Int) :
    (List α × V) × (List α × V) × Int :=
  (placeSide b a e.1, placeSide b a e.2.1, e.2.2)

/-- **A directed local edge placed** at the address `a`. -/
def placeLocal (a : List α) (e : V × V × Int) : (List α × V) × (List α × V) × Int :=
  ((a, e.1), (a, e.2.1), e.2.2)

/-- Placing link edges keeps their gain. -/
theorem gainOf_map_placeLink (b a : List α) (l : List ((Bool × V) × (Bool × V) × Int)) :
    gainOf (l.map (placeLink b a)) = gainOf l := by
  simp [gainOf, placeLink, Function.comp_def]

/-- Placing local edges keeps their gain. -/
theorem gainOf_map_placeLocal (a : List α) (l : List (V × V × Int)) :
    gainOf (l.map (placeLocal a)) = gainOf l := by
  simp [gainOf, placeLocal, Function.comp_def]

variable [DecidableEq α] [DecidableEq V]

/-- The local edges placed at `a` meet only local vertices of `a`. -/
theorem countAt_map_placeLocal (s : Bool) (a c : List α) (v : V) (l : List (V × V × Int)) :
    countAt s (l.map (placeLocal a)) (c, v) = if a = c then countAt s l v else 0 := by
  unfold countAt
  rw [List.countP_map]
  split
  · next h =>
    subst h
    refine List.countP_congr fun e _ => ?_
    cases s <;> simp [endOf, placeLocal] <;> exact decide_eq_true_iff.symm
  · next h =>
    refine List.countP_eq_zero.mpr fun e _ => ?_
    cases s <;> simp [endOf, placeLocal, h]

/-- At `(c, v)`, the placed edges of a link count those with an end `(true, v)` when `a = c` and
those with an end `(false, v)` when `b = c`, both when `a = b = c`. -/
theorem countAt_map_placeLink (s : Bool) (b a c : List α) (v : V)
    (l : List ((Bool × V) × (Bool × V) × Int)) :
    countAt s (l.map (placeLink b a)) (c, v) =
      (if a = c then countAt s l (true, v) else 0) +
        (if b = c then countAt s l (false, v) else 0) := by
  induction l with
  | nil => simp [countAt]
  | cons e l ih =>
    simp only [countAt, List.map_cons, List.countP_cons] at ih ⊢
    rw [ih]
    obtain ⟨⟨t, w⟩, ⟨t', w'⟩, k⟩ := e
    by_cases ha : a = c <;> by_cases hb : b = c <;> cases s <;> cases t <;> cases t' <;>
      simp [endOf, placeLink, placeSide, ha, hb] <;> split_ifs <;> omega

/-- **Local edges placed at distinct addresses**: at `(c, v)` only those of `c` count. -/
theorem countAt_flatMap_placeLocal (s : Bool) {os : List (List α)} (hos : os.Nodup)
    (f : List α → List (V × V × Int)) (c : List α) (v : V) :
    countAt s (os.flatMap fun a => (f a).map (placeLocal a)) (c, v) =
      if c ∈ os then countAt s (f c) v else 0 := by
  rw [countAt_flatMap]
  simp only [countAt_map_placeLocal]
  rw [← List.sum_toFinset _ hos, Finset.sum_ite_eq']
  simp

/-- **Link edges placed at distinct addresses**, each `a` with its other end at `par a`: at
`(c, v)`, the edges of `c` on its side `true`, and those of each `a` with `par a = c` on the side
`false`. -/
theorem countAt_flatMap_placeLink (s : Bool) {os : List (List α)} (hos : os.Nodup)
    (par : List α → List α) (f : List α → List ((Bool × V) × (Bool × V) × Int)) (c : List α)
    (v : V) :
    countAt s (os.flatMap fun a => (f a).map (placeLink (par a) a)) (c, v) =
      (if c ∈ os then countAt s (f c) (true, v) else 0) +
        ∑ a ∈ os.toFinset with par a = c, countAt s (f a) (false, v) := by
  rw [countAt_flatMap]
  simp only [countAt_map_placeLink]
  rw [← List.sum_toFinset _ hos, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_filter]
  simp

end Placing

/-! ## Marked address trees -/

namespace AddressTree

variable {ι : Type u} {α : Type w} {V : Type x} [DecidableEq α] [DecidableEq V]

section Marked

variable (K : MarkingScheme ι V) (T : AddressTree ι α) (m : Marking α)

/-- The link edges of the link of the address `a` to its parent: those of the pair of the
position of the link in the parent and of its position in `a`. -/
def pairEdges (a : List α) : List (SchemeEdge (Bool × V)) :=
  K.linkEdges (T.label a.tail) (T.down a) (T.label a) (T.up a)

/-- The chosen local edges of the address `a`. -/
def localsAt (a : List α) : List (V × V × Int) :=
  chosenEdges (K.localEdges (T.label a)) (m.locals a)

/-- **The chosen edges of the record of the address `a`**, on the link to its parent. -/
def recordAt (a : List α) : List ((Bool × V) × (Bool × V) × Int) :=
  chosenEdges (T.pairEdges K a) (m.record a)

/-- **The chosen edges of a marked tree**, placed at the addresses: the local edges of each
address, and the record of each address other than the root, on the link to its parent. -/
def markedEdges : List ((List α × V) × (List α × V) × Int) :=
  (T.addresses.flatMap fun a => (T.localsAt K m a).map (placeLocal a)) ++
    (T.addresses.filter (· ≠ [])).flatMap fun a => (T.recordAt K m a).map (placeLink a.tail a)

/-- **The number of chosen edges that leave** (`s = false`) **or enter** (`s = true`) **the local
vertex `v` of the address `a`**. -/
def degree (s : Bool) (a : List α) (v : V) : Nat := countAt s (T.markedEdges K m) (a, v)

/-- **The gain of the marking**: the sum of the gains of its chosen edges. -/
def markedGain : Int := gainOf (T.markedEdges K m)

/-- The gain of the address `a`: of its chosen local edges and, other than at the root, of its
record. -/
def ownGain (a : List α) : Int :=
  gainOf (T.localsAt K m a) + if a = [] then 0 else gainOf (T.recordAt K m a)

/-- **A valid marking**: each record has one choice for each link edge, in an allowed direction
when it chooses one, and at every local vertex at most one chosen edge leaves and at most one
enters. -/
structure MarkingValid : Prop where
  /-- Each record has one choice for each link edge of its link. -/
  record_length : ∀ a ∈ T.addresses, a ≠ [] → (m.record a).length = (T.pairEdges K a).length
  /-- Each record chooses only allowed directions: it is the paper's record, the chosen link edges
  with their directions. -/
  record_allowed : ∀ a ∈ T.addresses, a ≠ [] → ∀ p ∈ (T.pairEdges K a).zip (m.record a),
    p.2 = none ∨ p.1.pick p.2 ≠ none
  /-- At most one chosen edge leaves, and at most one enters, each local vertex. -/
  degree_le : ∀ a ∈ T.addresses, ∀ v ∈ K.vertices (T.label a), ∀ s, T.degree K m s a v ≤ 1

/-- **The sources** (`s = false`) **or the sinks** (`s = true`) among the local vertices of the
address `a`: one more chosen edge leaves a source than enters it, and one more enters a sink than
leaves it. -/
def surplusAt (s : Bool) (a : List α) : Finset V :=
  (K.vertices (T.label a)).toFinset.filter fun v =>
    T.degree K m s a v = T.degree K m (!s) a v + 1

/-- **The number of sources** (`s = false`) **or of sinks** (`s = true`) among the local vertices
of the addresses of `X`. -/
def surplusCount (s : Bool) (X : Finset (List α)) : Nat := ∑ a ∈ X, (T.surplusAt K m s a).card

/-- **The subtree at the address `a`**: the addresses that end with `a`. -/
def subtreeAt (a : List α) : Finset (List α) := T.addresses.toFinset.filter (a <:+ ·)

/-- **The profile** of an address other than the root: the indices and the positions of the link
to its parent, in the parent and in the address, its record, and the numbers of sources and of
sinks of its subtree. -/
def profile (a : List α) : (ι × Nat × ι × Nat) × List (Option Bool) × Nat × Nat :=
  ((T.label a.tail, T.down a, T.label a, T.up a), m.record a,
    T.surplusCount K m false (T.subtreeAt a), T.surplusCount K m true (T.subtreeAt a))

/-- **A repeat**: an address `g` other than the root, and a strict descendant `x' :: (c₀ ++ g)`,
both of the tree, with one profile; the paper's `γ` above `γ'`. -/
def IsRepeat (g c₀ : List α) (x' : α) : Prop :=
  g ∈ T.addresses ∧ g ≠ [] ∧ x' :: (c₀ ++ g) ∈ T.addresses ∧
    T.profile K m g = T.profile K m (x' :: (c₀ ++ g))

end Marked

variable {K : MarkingScheme ι V} {T : AddressTree ι α} {m : Marking α}

/-- **The degree of a local vertex** in a tree with distinct addresses: the chosen local edges of
its address, the record of its address on the side `true`, and the records of the children of its
address on the side `false`. -/
theorem degree_eq (hT : T.addresses.Nodup) (s : Bool) (c : List α) (v : V) :
    T.degree K m s c v =
      (if c ∈ T.addresses then countAt s (T.localsAt K m c) v else 0) +
        ((if c ∈ T.addresses ∧ c ≠ [] then countAt s (T.recordAt K m c) (true, v) else 0) +
          ∑ a ∈ T.addresses.toFinset with a ≠ [] ∧ a.tail = c,
            countAt s (T.recordAt K m a) (false, v)) := by
  rw [degree, markedEdges, countAt_append, countAt_flatMap_placeLocal s hT,
    countAt_flatMap_placeLink s (hT.filter _)]
  simp [List.mem_filter, List.toFinset_filter, Finset.filter_filter]

omit [DecidableEq V] in
/-- **The gain of a marked tree** with distinct addresses is the sum of the gains of its
addresses, each link counted with the address below it. -/
theorem markedGain_eq (hT : T.addresses.Nodup) :
    T.markedGain K m = ∑ a ∈ T.addresses.toFinset, T.ownGain K m a := by
  rw [markedGain, markedEdges, gainOf_append, gainOf_flatMap, gainOf_flatMap]
  simp only [gainOf_map_placeLocal, gainOf_map_placeLink]
  rw [← List.sum_toFinset _ hT, ← List.sum_toFinset _ (hT.filter _), List.toFinset_filter,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a = [] <;> simp [ownGain, h]

/-- The subtree at `a` holds the addresses of the tree that end with `a`. -/
theorem mem_subtreeAt {a b : List α} : b ∈ T.subtreeAt a ↔ b ∈ T.addresses ∧ a <:+ b := by
  simp [subtreeAt]

/-- The subtree at the root holds every address. -/
theorem subtreeAt_nil : T.subtreeAt [] = T.addresses.toFinset := by
  simp [subtreeAt]

/-- **A repeat has one key**: the two addresses have the same index and the same positions of the
links to their parents, whose parents have the same index, and the same record. -/
theorem IsRepeat.key {g c₀ : List α} {x' : α} (h : T.IsRepeat K m g c₀ x') :
    T.label (c₀ ++ g) = T.label g.tail ∧ T.down (x' :: (c₀ ++ g)) = T.down g ∧
      T.label (x' :: (c₀ ++ g)) = T.label g ∧ T.up (x' :: (c₀ ++ g)) = T.up g ∧
        m.record (x' :: (c₀ ++ g)) = m.record g := by
  have hp := h.2.2.2
  simp only [profile, List.tail_cons, Prod.mk.injEq] at hp
  exact ⟨hp.1.1.symm, hp.1.2.1.symm, hp.1.2.2.1.symm, hp.1.2.2.2.symm, hp.2.1.symm⟩

/-- In a repeat, the descendant has the link edges of `g`. -/
theorem IsRepeat.pairEdges_eq {g c₀ : List α} {x' : α} (h : T.IsRepeat K m g c₀ x') :
    T.pairEdges K (x' :: (c₀ ++ g)) = T.pairEdges K g := by
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := h.key
  simp only [pairEdges, List.tail_cons, h₁, h₂, h₃, h₄]

/-- In a repeat, the descendant has the chosen record edges of `g`. -/
theorem IsRepeat.recordAt_eq {g c₀ : List α} {x' : α} (h : T.IsRepeat K m g c₀ x') :
    T.recordAt K m (x' :: (c₀ ++ g)) = T.recordAt K m g := by
  simp only [recordAt, h.pairEdges_eq, h.key.2.2.2.2]

/-- In a repeat, the two subtrees have the same numbers of sources and of sinks. -/
theorem IsRepeat.surplusCount_eq {g c₀ : List α} {x' : α} (h : T.IsRepeat K m g c₀ x')
    (s : Bool) : T.surplusCount K m s (T.subtreeAt g) =
      T.surplusCount K m s (T.subtreeAt (x' :: (c₀ ++ g))) := by
  have hp := h.2.2.2
  simp only [profile, Prod.mk.injEq] at hp
  cases s
  · exact hp.2.2.1
  · exact hp.2.2.2

end AddressTree

end Matchings
end Contraction
