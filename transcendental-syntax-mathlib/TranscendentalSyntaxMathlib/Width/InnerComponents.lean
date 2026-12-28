import TranscendentalSyntaxMathlib.Width.StepCycles

/-!
# Inner components of matchings

The first sentence of Proposition 7.15(1) "Contraction" (RES-083) of Paper IV (Resources),
Section 7.8 ("Reductions"), by its proof (Appendix A.6, "Reductions"): for a finite programme `P`,
a set of symbols `R` and an inner partner set `I`, the components of the matchings of `P` have
bounded size exactly when the graph `G_I` of the proof has no cycle (`boundedComponents_iff`).
That this is decidable is in `Width/InnerComponentDecision.lean`.

* **Partner sets and inner links** (`PartnerSet`, `IsInnerLink`, `innerPart`): a partner set is a
  symmetric set of pairs of partners on `R`, read as a relation on positions, a position being an
  index with a place in its clause. A link of a matching is inner when the positions of its two
  ends form a pair of `I`; the inner part of a matching keeps its instances and its inner links.
* **Components** (`innerComponent`, `BoundedComponents`): the component of an instance `v` holds
  the instances that `v` reaches along inner links, by the core's `Reaches` in the inner part. The
  components have bounded size when one number bounds them in every matching of `P` on `R`.
* **`G_I`, read on steps** (`InnerStepEdge`, `HasInnerCycle`). The proof's `G_I` has the vertices
  `(r, 0)` and `(r, 1)` for the positions `r`, an edge from `(r, 0)` to `(r', 1)` for each pair
  `(r, r')` of `I`, and one from `(r, 1)` to `(r', 0)` for different positions `r ≠ r'` of one
  index. On a cycle, each edge of the second kind is a step of Section 7.7 (`Step`, `IsStep`,
  `Width/WalkMatchings.lean`), entered at `r` and left at `r'`, both positions on `R` as they lie
  in pairs of `I`; and two such steps follow each other through an edge of the first kind exactly
  when the step graph has an edge between them whose pair lies in `I`. So the cycles of `G_I` are
  the closed walks along these edges of the step graph, and `G_I` has a cycle exactly when a step
  returns to itself along them.
* **A cycle gives components of every size** (`innerComponent_walkMatching`,
  `not_boundedComponents_of_hasInnerCycle`). A step that returns to itself lies on a closed walk
  (`exists_cycle_through`, `Width/StepCycles.lean`). The matching of `N + 1` copies of that walk
  (`walkMatching`) is a matching of `P` on `R` all of whose links are inner, and it is connected,
  so its first instance has a component of more than `N` instances: "a closed walk of `G_I`,
  repeated and realised with fresh instances, gives components of every size".
* **Trails** (`IsTrail`, `trailEnd`, `exists_trail`). A path in a component is read as a trail: a
  list of inner links, each read from the occurrence at which it leaves an instance to the one at
  which it enters the next, each instance being left at another occurrence than the one at which
  it was entered. Every instance that `v` reaches ends a trail from `v`: a walk that leaves an
  instance at the occurrence at which it entered it goes back along the same link, as no
  occurrence is in two links (`Linked.eq_of_linked`), and the two crossings are dropped. This is
  the proof's "two links at one instance meet different occurrences".
* **Without a cycle, trails are short** (`IsTrail.innerStepEdge`, `reachCount_lt`,
  `IsTrail.length_le`). The instances between the links of a trail are steps, each joined to the
  next by an edge of `G_I`. Without a cycle, the number of steps that a step reaches along these
  edges falls from each step to the next, so a trail has at most `|F| + 2` links, for any finite
  set `F` that holds every step.
* **Without a cycle, the components are bounded** (`IsTrail.eq_of_map`, `card_innerComponent_le`,
  `boundedComponents_of_not_hasInnerCycle`). As the link at an occurrence is unique, a trail from
  `v` is fixed by the places at which it leaves its instances, so the component of `v` maps
  injectively into the lists of at most `|F| + 2` places of positions on `R` (`listsWithin`).
  These lists, drawn from a set `S` of places, are at most `(|S| + 1)^(|F| + 2)`
  (`card_listsWithin_le`).

Readings:
* The matchings are those of `P` on `R`, and the components those of their inner links. A
  matching for `I`, whose links all lie in `I`, is its own inner part (`innerPart_eq_self`), and
  the inner part of a matching is a matching for `I` with the same components
  (`IsMatching.innerPart`, `innerComponent_innerPart`); so the components have the same sizes
  when they are read on the matchings for `I`.
* The statement prints no bound. The proof's `1 + δ + ⋯ + δ^|pos|`, from paths of at most `|pos|`
  links, is not stated; the bound here is the number of lists of at most `|F| + 2` places, for
  the set `F` of the pairs of positions on `R` of one index.
* The proof's remark that the components are then trees is not stated: the count follows trails
  and does not use it. Loops and parallel links, which the proof counts as cycles of a component,
  need no special case.

Uses, from the core: `Clause`; the `symbol` of a literal and `Complementary`; `Interaction` with
`instances`, `links`, `endpoints`, `Linked`, `Adjacent` and `Reaches`, `Linked.symm` and
`Linked.eq_of_linked`; `Occurrence` with `inst` and `pos`, and `Occurrence.eq_mk`; `Link`. From
this package: `Width/StepCycles.lean` (`exists_cycle_through`), `Width/WalkMatchings.lean` (`Step`
with `index`, `entry` and `exit`, `IsStep`, `StepEdge`, `walkMatching`, `exitAt`, `entryAt`,
`exitAt_eq`, `entryAt_eq`, `mem_walkMatching_links`, `getElem?_walkMatching_instances`,
`length_walkMatching_instances`, `isMatching_walkMatching`, `connected_walkMatching`,
`cycle_chain_iff`, `cycle_chain_flatten_replicate`, `length_flatten_replicate`),
`Width/CycleRankOne.lean` (`positionsOnR`, `mem_positionsOnR`), `Width/RouteFlows.lean`
(`literalAt`, `PositionOn`) and `Width/Matchings.lean` (`IsMatching` with the fields `partners`
and `disjoint`). From Mathlib: `Cycle` with `Cycle.Chain` and `Cycle.Chain.imp`;
`List.Sublist.flatMap`; `List.IsChain` with
`List.isChain_nil`, `List.isChain_singleton`, `List.isChain_cons_cons` and `List.IsChain.tail`;
`Relation.TransGen` with `head'_iff`, `head` and `single`; `Relation.ReflTransGen` with
`head_induction_on`, `refl` and `tail`; `Fintype`; `Finset` with `Finset.range`, `Finset.filter`,
`card`, `Finset.univ`, `biUnion`, `image`, `insert` and `×ˢ`, and `Finset.mem_filter`,
`Finset.mem_range`, `Finset.card_range`, `Finset.card_lt_card`, `Finset.ssubset_iff_of_subset`,
`Finset.card_filter_le`, `Finset.mem_biUnion`, `Finset.mem_univ`, `Finset.mem_image`,
`Finset.mem_product`, `Finset.mem_singleton_self`, `Finset.mem_insert_self`,
`Finset.mem_insert_of_mem`, `Finset.mem_coe`, `Finset.card_le_card_of_injOn`,
`Finset.card_insert_le`, `Finset.card_image_le`, `Finset.card_product`, `Eq.le` and
`LE.le.trans`. From Lean's
library, besides the rules of equality and of the connectives:
`List.filter` with `List.filter_eq_self`, `List.mem_filter` and `List.filter_sublist`;
`List.Nodup` with `List.Nodup.sublist`; `List.map` with `List.map_cons`,
`List.mem_map` and `List.length_map`; `List.length` with `List.length_cons` and
`List.length_pos_iff`; `List.replicate`, `List.flatten` and `List.head?`;
`List.mem_cons`, `List.mem_singleton`, `List.mem_cons_self`, `List.mem_cons_of_mem`,
`List.cons.injEq`, `List.cons_ne_nil` and `List.getElem?_eq_getElem`; `decide` with
`of_decide_eq_true` and `decide_eq_true`; `Option.some.inj`; `Prod.ext`; `Nat.mod_lt`,
`Nat.mul_pos`, `Nat.succ_pos`, `Nat.zero_le`,
`Nat.le_mul_of_pos_right`, `Nat.not_succ_le_self`, `Nat.le_of_succ_le_succ`,
`Nat.not_succ_le_zero`, `Nat.one_le_pow`, `Nat.pow_succ`, `Nat.mul_add_one`, `Nat.add_le_add`,
`Nat.mul_le_mul_left`, `Nat.mul_comm` and `Nat.le_trans`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Partner sets, inner links and components -/

/-- **A partner set** (Paper IV (Resources), Section 7.8 "Reductions", before Proposition 7.15
"Contraction"): a symmetric set of pairs of partners on `R`, read as a relation `I` on positions,
each an index with a place in its clause. -/
structure PartnerSet (P : ι → Clause Symbol) (R : Symbol → Prop) (I : ι × Nat → ι × Nat → Prop) :
    Prop where
  /-- The set is symmetric. -/
  symm : ∀ {r r' : ι × Nat}, I r r' → I r' r
  /-- Its pairs hold partners on `R`: complementary literals of a symbol in `R`. -/
  partners : ∀ {r r' : ι × Nat}, I r r' → ∃ a b, literalAt P r.1 r.2 = some a ∧
    literalAt P r'.1 r'.2 = some b ∧ R a.symbol ∧ a.Complementary b

/-- **An inner link** of `Γ` for `I` (Section 7.8): a link whose ends lie at instances of indices
`i` and `i'` such that their positions, `(i, p)` and `(i', p')` for the places `p` and `p'` of the
ends, form a pair of `I`. -/
def IsInnerLink (I : ι × Nat → ι × Nat → Prop) (Γ : TranscendentalSyntax.Interaction ι)
    (l : Link) : Prop :=
  ∃ i i', Γ.instances[l.1.inst]? = some i ∧ Γ.instances[l.2.inst]? = some i' ∧
    I (i, l.1.pos) (i', l.2.pos)

open scoped Classical in
/-- **The inner part of `Γ`** for `I`: its instances, with its inner links only. -/
noncomputable def innerPart (I : ι × Nat → ι × Nat → Prop)
    (Γ : TranscendentalSyntax.Interaction ι) : TranscendentalSyntax.Interaction ι where
  instances := Γ.instances
  links := Γ.links.filter fun l => decide (IsInnerLink I Γ l)

open scoped Classical in
/-- **The component of the instance `v`** in the inner links of `Γ` (Section 7.8): the instances
of `Γ` that `v` reaches along inner links, by the core's `Reaches` in the inner part. -/
noncomputable def innerComponent (I : ι × Nat → ι × Nat → Prop)
    (Γ : TranscendentalSyntax.Interaction ι) (v : Nat) : Finset Nat :=
  (Finset.range Γ.instances.length).filter fun w => (innerPart I Γ).Reaches v w

/-- **The components of the matchings of `P` have bounded size** (Proposition 7.15(1)): one number
bounds the number of instances of every component of the inner links of every matching of `P` on
`R`. -/
def BoundedComponents (P : ι → Clause Symbol) (R : Symbol → Prop)
    (I : ι × Nat → ι × Nat → Prop) : Prop :=
  ∃ N, ∀ Γ, IsMatching P R Γ → ∀ v, (innerComponent I Γ v).card ≤ N

/-- **The edges of `G_I`, read on steps** (Appendix A.6, proof of Proposition 7.15): the edges of
the step graph from `s` to `s'` whose pair, the position at which `s` is left and the one at which
`s'` is entered, lies in `I`. -/
def InnerStepEdge (P : ι → Clause Symbol) (R : Symbol → Prop) (I : ι × Nat → ι × Nat → Prop)
    (s s' : Step ι) : Prop :=
  StepEdge P R s s' ∧ I (s.index, s.exit) (s'.index, s'.entry)

/-- **`G_I` has a cycle** (Appendix A.6, proof of Proposition 7.15): some step returns to itself
along edges of `G_I`. -/
def HasInnerCycle (P : ι → Clause Symbol) (R : Symbol → Prop) (I : ι × Nat → ι × Nat → Prop) :
    Prop :=
  ∃ s, Relation.TransGen (InnerStepEdge P R I) s s

section InnerParts

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {I : ι × Nat → ι × Nat → Prop}
  {Γ : TranscendentalSyntax.Interaction ι}

/-- The two positions of a pair of a partner set are positions on `R`. -/
theorem PartnerSet.positionOn (hI : PartnerSet P R I) {r r' : ι × Nat} (h : I r r') :
    PositionOn P R r.1 r.2 ∧ PositionOn P R r'.1 r'.2 := by
  obtain ⟨a, -, ha, -, hR, -⟩ := hI.partners h
  obtain ⟨a', -, ha', -, hR', -⟩ := hI.partners (hI.symm h)
  exact ⟨⟨a, ha, hR⟩, ⟨a', ha', hR'⟩⟩

/-- The links of the inner part are links of `Γ`. -/
theorem linked_of_innerPart {o o' : Occurrence} (h : (innerPart I Γ).Linked o o') :
    Γ.Linked o o' := by
  rcases h with h | h
  · exact Or.inl (List.mem_filter.mp h).1
  · exact Or.inr (List.mem_filter.mp h).1

/-- **The ends of an inner link**, read in either direction, lie at positions that form a pair of
`I`. -/
theorem exists_of_linked_innerPart (hI : PartnerSet P R I) {o o' : Occurrence}
    (h : (innerPart I Γ).Linked o o') : ∃ i i', Γ.instances[o.inst]? = some i ∧
      Γ.instances[o'.inst]? = some i' ∧ I (i, o.pos) (i', o'.pos) := by
  classical
  rcases h with h | h
  · exact of_decide_eq_true (List.mem_filter.mp h).2
  · obtain ⟨i, i', h₁, h₂, h₃⟩ := of_decide_eq_true (List.mem_filter.mp h).2
    exact ⟨i', i, h₂, h₁, hI.symm h₃⟩

/-- When all the links of `Γ` are inner, its inner part is `Γ`. -/
theorem innerPart_eq_self (h : ∀ l ∈ Γ.links, IsInnerLink I Γ l) : innerPart I Γ = Γ := by
  classical
  unfold innerPart
  rw [List.filter_eq_self.mpr fun l hl => decide_eq_true (h l hl)]

/-- The members of the component of `v` are the instances that `v` reaches along inner links. -/
theorem mem_innerComponent {v w : Nat} :
    w ∈ innerComponent I Γ v ↔ w < Γ.instances.length ∧ (innerPart I Γ).Reaches v w := by
  classical
  unfold innerComponent
  rw [Finset.mem_filter, Finset.mem_range]

/-- **The inner part of a matching is a matching for `I`** (Section 7.8): a matching of `P` on `R`
all of whose links are inner. -/
theorem IsMatching.innerPart (hΓ : IsMatching P R Γ) : IsMatching P R (innerPart I Γ) ∧
    ∀ l ∈ (innerPart I Γ).links, IsInnerLink I (innerPart I Γ) l := by
  classical
  refine ⟨⟨fun l hl => hΓ.partners l (List.mem_filter.mp hl).1, ?_⟩,
    fun l hl => of_decide_eq_true (List.mem_filter.mp hl).2⟩
  exact hΓ.disjoint.sublist (List.filter_sublist.flatMap _)

/-- **A matching and its inner part have the same components**, so the components of the matchings
of `P` are those of its matchings for `I`. -/
theorem innerComponent_innerPart (v : Nat) :
    innerComponent I (innerPart I Γ) v = innerComponent I Γ v := by
  classical
  have h : innerPart I (innerPart I Γ) = innerPart I Γ :=
    innerPart_eq_self fun l hl => of_decide_eq_true (List.mem_filter.mp hl).2
  ext w
  rw [mem_innerComponent, mem_innerComponent, h]
  exact Iff.rfl

end InnerParts

/-! ## A cycle of `G_I` gives components of every size -/

section Unbounded

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {I : ι × Nat → ι × Nat → Prop}

/-- **A closed walk of `G_I` gives a component of its length** (Appendix A.6, proof of
Proposition 7.15): for a nonempty list of steps around which `InnerStepEdge` holds, its matching
(`walkMatching`) is a matching of `P` on `R` all of whose links are inner; it is connected, so the
component of its first instance has as many instances as the list has steps. -/
theorem innerComponent_walkMatching {V : List (Step ι)} (hV : V ≠ [])
    (h : (V : Cycle (Step ι)).Chain (InnerStepEdge P R I)) :
    IsMatching P R (walkMatching V) ∧ (innerComponent I (walkMatching V) 0).card = V.length := by
  have hinner : innerPart I (walkMatching V) = walkMatching V := by
    refine innerPart_eq_self fun l hl => ?_
    obtain ⟨i, hi, rfl⟩ := mem_walkMatching_links.mp hl
    have hi' : (i + 1) % V.length < V.length := Nat.mod_lt _ (by omega)
    have he := (cycle_chain_iff hV).mp h i hi _ _ (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem hi')
    refine ⟨V[i].index, V[(i + 1) % V.length].index, ?_, ?_, ?_⟩
    · show (walkMatching V).instances[i]? = _
      rw [getElem?_walkMatching_instances, List.getElem?_eq_getElem hi]
      rfl
    · show (walkMatching V).instances[(i + 1) % V.length]? = _
      rw [getElem?_walkMatching_instances, List.getElem?_eq_getElem hi']
      rfl
    · show I (V[i].index, exitAt V i) (V[(i + 1) % V.length].index, entryAt V ((i + 1) % V.length))
      rw [exitAt_eq (List.getElem?_eq_getElem hi), entryAt_eq (List.getElem?_eq_getElem hi')]
      exact he.2
  refine ⟨isMatching_walkMatching ⟨hV, h.imp fun _ _ e => e.1⟩, ?_⟩
  have hconn := connected_walkMatching hV
  have hc : innerComponent I (walkMatching V) 0 = Finset.range V.length := by
    ext w
    rw [mem_innerComponent, hinner, length_walkMatching_instances, Finset.mem_range]
    refine ⟨fun hw => hw.1, fun hw => ⟨hw, hconn.2 w ?_⟩⟩
    rw [length_walkMatching_instances]
    exact hw
  rw [hc, Finset.card_range]

/-- **A cycle of `G_I` gives components of every size** (Appendix A.6, proof of
Proposition 7.15: "a closed walk of `G_I`, repeated and realised with fresh instances, gives
components of every size"): a cycle through a step that returns to itself is a closed walk
(`exists_cycle_through`), and the matching of `N + 1` copies of it has a component of more than
`N` instances. -/
theorem not_boundedComponents_of_hasInnerCycle (h : HasInnerCycle P R I) :
    ¬ BoundedComponents P R I := by
  classical
  rintro ⟨N, hN⟩
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, hst, hts⟩ := Relation.TransGen.head'_iff.mp hs
  obtain ⟨L, -, hch, -⟩ := exists_cycle_through hst hts
  have hV : (List.replicate (N + 1) (s :: L)).flatten ≠ [] := by
    rw [← List.length_pos_iff, length_flatten_replicate]
    exact Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos _)
  obtain ⟨hΓ, hcard⟩ := innerComponent_walkMatching hV
    (cycle_chain_flatten_replicate (List.cons_ne_nil s L) hch (Nat.succ_pos N))
  have h₁ := hN _ hΓ 0
  rw [hcard, length_flatten_replicate] at h₁
  have h₂ : N + 1 ≤ (N + 1) * (s :: L).length := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact Nat.not_succ_le_self N (h₂.trans h₁)

end Unbounded

/-! ## Trails of inner links -/

section Trails

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {I : ι × Nat → ι × Nat → Prop}
  {Γ : TranscendentalSyntax.Interaction ι}

variable (I Γ) in
/-- **A trail of inner links** of `Γ` from the instance `v` (Appendix A.6, proof of
Proposition 7.15: "a path in a component"): a list of pairs `(o, o')` of occurrences, each joined
by an inner link, read from `o`, at which it leaves an instance, to `o'`, at which it enters the
next one. The first leaves `v`, and each next one leaves the instance that the one before it
entered, at another place than the one at which it entered. -/
structure IsTrail (v : Nat) (T : List (Occurrence × Occurrence)) : Prop where
  /-- Each pair is joined by an inner link. -/
  linked : ∀ x ∈ T, (innerPart I Γ).Linked x.1 x.2
  /-- The first pair leaves `v`. -/
  start : ∀ x ∈ T.head?, x.1.inst = v
  /-- Each next pair leaves the instance that the one before it entered, at another place. -/
  chain : T.IsChain fun x y => y.1.inst = x.2.inst ∧ y.1.pos ≠ x.2.pos

/-- **The end of a trail** from `v`: the instance that its last link enters, or `v`. -/
def trailEnd : Nat → List (Occurrence × Occurrence) → Nat
  | v, [] => v
  | _, x :: T => trailEnd x.2.inst T

/-- The rest of a trail is a trail from the instance that its first link enters. -/
theorem IsTrail.tail {v : Nat} {x : Occurrence × Occurrence} {T : List (Occurrence × Occurrence)}
    (h : IsTrail I Γ v (x :: T)) : IsTrail I Γ x.2.inst T where
  linked y hy := h.linked y (List.mem_cons_of_mem x hy)
  start y hy := by
    cases T with
    | nil => cases hy
    | cons z T =>
      obtain rfl : z = y := Option.some.inj hy
      exact (List.isChain_cons_cons.mp h.chain).1.1
  chain := h.chain.tail

/-- Reaching along the links of an interaction is the reflexive and transitive closure of its
adjacency. -/
theorem reflTransGen_of_reaches {δ : TranscendentalSyntax.Interaction ι} {n m : Nat}
    (h : δ.Reaches n m) : Relation.ReflTransGen δ.Adjacent n m := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.tail hadj

/-- **The instances that `v` reaches along inner links end trails from `v`** (Appendix A.6, proof
of Proposition 7.15: "two links at one instance meet different occurrences"). A walk along inner
links that leaves an instance at the occurrence at which it entered goes back along the same link,
as no occurrence is in two links (`Linked.eq_of_linked`); that link and the one before it are
dropped. -/
theorem exists_trail (hnd : Γ.endpoints.Nodup) {v w : Nat} (h : (innerPart I Γ).Reaches v w) :
    ∃ T, IsTrail I Γ v T ∧ trailEnd v T = w := by
  have h' := reflTransGen_of_reaches h
  clear h
  induction h' using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], ⟨by simp, by simp, List.isChain_nil⟩, rfl⟩
  | @head a c hac _ ih =>
    obtain ⟨T, hT, hend⟩ := ih
    obtain ⟨o, o', hl, ho, ho'⟩ :
        ∃ o o', (innerPart I Γ).Linked o o' ∧ o.inst = a ∧ o'.inst = c := by
      obtain ⟨l, hl, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hac
      · exact ⟨l.1, l.2, Or.inl hl, h₁, h₂⟩
      · exact ⟨l.2, l.1, Or.inr hl, h₂, h₁⟩
    cases T with
    | nil =>
      refine ⟨[(o, o')], ⟨fun x hx => ?_, fun x hx => ?_, List.isChain_singleton _⟩, ?_⟩
      · rw [List.mem_singleton] at hx
        subst hx
        exact hl
      · cases Option.some.inj hx
        exact ho
      · show o'.inst = _
        rw [ho']
        exact hend
    | cons y T =>
      have hy₁ : y.1.inst = c := hT.start y rfl
      by_cases hy : y.1.pos = o'.pos
      · have hyo : y.1 = o' := Occurrence.eq_mk (hy₁.trans ho'.symm) hy
        have hlink := linked_of_innerPart (hT.linked y (List.mem_cons_self ..))
        rw [hyo] at hlink
        have hy₂ : y.2 = o := hlink.eq_of_linked hnd (linked_of_innerPart hl).symm
        have hT' := hT.tail
        have hend' : trailEnd y.2.inst T = _ := hend
        rw [hy₂, ho] at hT' hend'
        exact ⟨T, hT', hend'⟩
      · refine ⟨(o, o') :: y :: T, ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hl
          · exact hT.linked x hx
        · cases Option.some.inj hx
          exact ho
        · exact List.isChain_cons_cons.mpr ⟨⟨hy₁.trans ho'.symm, hy⟩, hT.chain⟩
        · show trailEnd o'.inst (y :: T) = _
          rw [ho']
          exact hend

/-- **Three consecutive links of a trail give an edge of `G_I`** (Appendix A.6, proof of
Proposition 7.15): the instance between the first two is a step, entered and left at different
places of one index, and so is the instance between the last two; the second link joins them, and
its positions form a pair of `I`. -/
theorem IsTrail.innerStepEdge (hI : PartnerSet P R I) {v : Nat}
    {x y z : Occurrence × Occurrence} {T : List (Occurrence × Occurrence)}
    (h : IsTrail I Γ v (x :: y :: z :: T)) {i i' : ι} (hi : Γ.instances[x.2.inst]? = some i)
    (hi' : Γ.instances[y.2.inst]? = some i') :
    InnerStepEdge P R I ⟨i, x.2.pos, y.1.pos⟩ ⟨i', y.2.pos, z.1.pos⟩ := by
  have hc := h.chain
  simp only [List.isChain_cons_cons] at hc
  obtain ⟨⟨hxy, hxy'⟩, ⟨hyz, hyz'⟩, -⟩ := hc
  obtain ⟨j, j', hj, hj', hx⟩ := exists_of_linked_innerPart hI (h.linked x (by simp))
  obtain ⟨k, k', hk, hk', hy⟩ := exists_of_linked_innerPart hI (h.linked y (by simp))
  obtain ⟨m, m', hm, -, hz⟩ := exists_of_linked_innerPart hI (h.linked z (by simp))
  rw [hi] at hj'
  rw [hxy, hi] at hk
  rw [hi'] at hk'
  rw [hyz, hi'] at hm
  cases Option.some.inj hj'
  cases Option.some.inj hk
  cases Option.some.inj hk'
  cases Option.some.inj hm
  exact ⟨⟨⟨(hI.positionOn hx).2, (hI.positionOn hy).1, fun e => hxy' e.symm⟩,
    ⟨(hI.positionOn hy).2, (hI.positionOn hz).1, fun e => hyz' e.symm⟩, hI.partners hy⟩, hy⟩

open scoped Classical in
/-- The steps of a finite set `F` that `s` reaches along edges of `G_I`, counted. -/
noncomputable def reachCount (P : ι → Clause Symbol) (R : Symbol → Prop)
    (I : ι × Nat → ι × Nat → Prop) (F : Finset (Step ι)) (s : Step ι) : Nat :=
  (F.filter fun t => Relation.TransGen (InnerStepEdge P R I) s t).card

/-- **Without a cycle, the count falls along each edge of `G_I`**: when `F` holds every step, the
steps that `s'` reaches are among those that `s` reaches, and `s'` is one of these but not one of
those. -/
theorem reachCount_lt (hc : ¬ HasInnerCycle P R I) {F : Finset (Step ι)}
    (hF : ∀ s, IsStep P R s → s ∈ F) {s s' : Step ι} (e : InnerStepEdge P R I s s') :
    reachCount P R I F s' < reachCount P R I F s := by
  classical
  unfold reachCount
  refine Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset fun t ht => ?_).mpr ⟨s', ?_, fun hs' => ?_⟩)
  · rw [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, .head e ht.2⟩
  · exact Finset.mem_filter.mpr ⟨hF _ e.1.2.1, .single e⟩
  · exact hc ⟨s', (Finset.mem_filter.mp hs').2⟩

/-- **Without a cycle of `G_I`, trails are short** (Appendix A.6, proof of Proposition 7.15): when
the finite set `F` holds every step, a trail has at most `|F| + 2` links. The instances between
its links are steps, each joined to the next by an edge of `G_I` (`IsTrail.innerStepEdge`), and
the number of steps that a step reaches falls along each edge (`reachCount_lt`). -/
theorem IsTrail.length_le (hI : PartnerSet P R I) (hc : ¬ HasInnerCycle P R I)
    {F : Finset (Step ι)} (hF : ∀ s, IsStep P R s → s ∈ F) {v : Nat}
    {T : List (Occurrence × Occurrence)} (h : IsTrail I Γ v T) : T.length ≤ F.card + 2 := by
  classical
  have key : ∀ (T : List (Occurrence × Occurrence)) (v : Nat) (x y : Occurrence × Occurrence)
      (i : ι), IsTrail I Γ v (x :: y :: T) → Γ.instances[x.2.inst]? = some i →
        T.length ≤ reachCount P R I F ⟨i, x.2.pos, y.1.pos⟩ := by
    intro T
    induction T with
    | nil => exact fun _ _ _ _ _ _ => Nat.zero_le _
    | cons z T ih =>
      intro v x y i hT hi
      obtain ⟨-, i', -, hi', -⟩ := exists_of_linked_innerPart hI (hT.linked y (by simp))
      have h₁ := ih x.2.inst y z i' hT.tail hi'
      have h₂ := reachCount_lt hc hF (hT.innerStepEdge hI hi hi')
      simp only [List.length_cons]
      omega
  match T, h with
  | [], _ => simp
  | [_], _ => simp
  | x :: y :: T, h =>
    obtain ⟨-, i, -, hi, -⟩ := exists_of_linked_innerPart hI (h.linked x (by simp))
    have h₁ := key T v x y i h hi
    have h₂ : reachCount P R I F ⟨i, x.2.pos, y.1.pos⟩ ≤ F.card := Finset.card_filter_le _ _
    simp only [List.length_cons]
    omega

/-- **A trail is fixed by the places at which it leaves its instances** (Appendix A.6, proof of
Proposition 7.15): two trails from `v` that leave their instances at the same places are equal,
as the link at an occurrence is unique (`Linked.eq_of_linked`). -/
theorem IsTrail.eq_of_map (hnd : Γ.endpoints.Nodup) : ∀ {v : Nat}
    {T T' : List (Occurrence × Occurrence)}, IsTrail I Γ v T → IsTrail I Γ v T' →
      T.map (fun x => x.1.pos) = T'.map (fun x => x.1.pos) → T = T'
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, _, _, he => by simp at he
  | _, _ :: _, [], _, _, he => by simp at he
  | _, x :: T, x' :: T', h, h', he => by
    simp only [List.map_cons, List.cons.injEq] at he
    have h₁ : x.1 = x'.1 := Occurrence.eq_mk ((h.start x rfl).trans (h'.start x' rfl).symm) he.1
    have hl' := linked_of_innerPart (h'.linked x' (List.mem_cons_self ..))
    rw [← h₁] at hl'
    have h₂ : x.2 = x'.2 :=
      (linked_of_innerPart (h.linked x (List.mem_cons_self ..))).eq_of_linked hnd hl'
    have hx : x = x' := Prod.ext h₁ h₂
    subst hx
    rw [IsTrail.eq_of_map hnd h.tail h'.tail he.2]

/-- The places at which a trail leaves its instances are places of positions on `R`, so they lie
in any set `S` that holds those places. -/
theorem IsTrail.mem_places (hI : PartnerSet P R I) {S : Finset Nat}
    (hS : ∀ j p, PositionOn P R j p → p ∈ S) {v : Nat} {T : List (Occurrence × Occurrence)}
    (h : IsTrail I Γ v T) : ∀ p ∈ T.map (fun x => x.1.pos), p ∈ S := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  obtain ⟨j, j', -, -, hj⟩ := exists_of_linked_innerPart hI (h.linked x hx)
  exact hS j _ (hI.positionOn hj).1

end Trails

/-! ## Without a cycle of `G_I`, the components are bounded -/

section Lists

variable {α : Type*} [DecidableEq α]

/-- **The lists of at most `n` members of `S`**, as a finite set; `listsUpTo`
(`Width/DisjointCertificate.lean`) lists those of `1` to `n` members of a list. -/
def listsWithin (S : Finset α) : Nat → Finset (List α)
  | 0 => {[]}
  | n + 1 => insert [] ((S ×ˢ listsWithin S n).image fun q => q.1 :: q.2)

/-- A list of at most `n` members of `S` is among `listsWithin S n`. -/
theorem mem_listsWithin {S : Finset α} :
    ∀ {n : Nat} {l : List α}, l.length ≤ n → (∀ p ∈ l, p ∈ S) → l ∈ listsWithin S n
  | 0, [], _, _ => Finset.mem_singleton_self _
  | _ + 1, [], _, _ => Finset.mem_insert_self _ _
  | _ + 1, p :: l, hl, hS => Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(p, l), Finset.mem_product.mpr ⟨hS p (List.mem_cons_self ..),
        mem_listsWithin (Nat.le_of_succ_le_succ hl) fun q hq => hS q (List.mem_cons_of_mem p hq)⟩,
        rfl⟩)
  | 0, _ :: _, hl, _ => absurd hl (Nat.not_succ_le_zero _)

/-- **The lists of at most `n` members of `S` are at most `(|S| + 1)^n`.** -/
theorem card_listsWithin_le (S : Finset α) : ∀ n, (listsWithin S n).card ≤ (S.card + 1) ^ n
  | 0 => by simp [listsWithin]
  | n + 1 => by
    have ih := card_listsWithin_le S n
    have h₁ : 1 ≤ (S.card + 1) ^ n := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h₂ : ((S ×ˢ listsWithin S n).image fun q => q.1 :: q.2).card ≤
        S.card * (listsWithin S n).card :=
      Nat.le_trans Finset.card_image_le (Finset.card_product _ _).le
    simp only [listsWithin]
    calc _ ≤ ((S ×ˢ listsWithin S n).image fun q => q.1 :: q.2).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ S.card * (S.card + 1) ^ n + (S.card + 1) ^ n :=
          Nat.add_le_add (Nat.le_trans h₂ (Nat.mul_le_mul_left _ ih)) h₁
      _ = (S.card + 1) ^ (n + 1) := by
          rw [Nat.pow_succ, Nat.mul_add_one, Nat.mul_comm S.card]

end Lists

section Bounded

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {I : ι × Nat → ι × Nat → Prop}

/-- **Without a cycle of `G_I`, a component has at most as many instances as there are lists of at
most `|F| + 2` places** (Appendix A.6, proof of Proposition 7.15), for a finite set `F` that holds
every step and a finite set `S` that holds the places of the positions on `R`. The component of
`v` maps injectively, by the places at which the trails to its instances leave their instances
(`exists_trail`, `IsTrail.eq_of_map`), into the lists of at most `|F| + 2` members of `S`
(`IsTrail.length_le`, `IsTrail.mem_places`). -/
theorem card_innerComponent_le (hI : PartnerSet P R I) (hc : ¬ HasInnerCycle P R I)
    {F : Finset (Step ι)} (hF : ∀ s, IsStep P R s → s ∈ F) {S : Finset Nat}
    (hS : ∀ j p, PositionOn P R j p → p ∈ S) {Γ : TranscendentalSyntax.Interaction ι}
    (hΓ : IsMatching P R Γ) (v : Nat) :
    (innerComponent I Γ v).card ≤ (listsWithin S (F.card + 2)).card := by
  classical
  have key : ∀ w ∈ innerComponent I Γ v, ∃ T, IsTrail I Γ v T ∧ trailEnd v T = w :=
    fun w hw => exists_trail hΓ.disjoint (mem_innerComponent.mp hw).2
  choose! g hg using key
  refine Finset.card_le_card_of_injOn (fun w => (g w).map fun x => x.1.pos) (fun w hw => ?_)
    (fun w hw w' hw' he => ?_)
  · refine Finset.mem_coe.mpr (mem_listsWithin ?_ ((hg w hw).1.mem_places hI hS))
    rw [List.length_map]
    exact (hg w hw).1.length_le hI hc hF
  · rw [← (hg w hw).2, ← (hg w' hw').2, IsTrail.eq_of_map hΓ.disjoint (hg w hw).1 (hg w' hw').1 he]

/-- **Without a cycle of `G_I`, the components are bounded** (Appendix A.6, proof of
Proposition 7.15): by `card_innerComponent_le`, for the finite set `F` of the pairs of positions on
`R` of one index and the set of the places of the positions on `R`. -/
theorem boundedComponents_of_not_hasInnerCycle [Fintype ι] (hI : PartnerSet P R I)
    (hc : ¬ HasInnerCycle P R I) : BoundedComponents P R I := by
  classical
  let F : Finset (Step ι) := Finset.univ.biUnion fun j =>
    (positionsOnR P R j ×ˢ positionsOnR P R j).image fun q => (⟨j, q.1, q.2⟩ : Step ι)
  have hF : ∀ s, IsStep P R s → s ∈ F := fun s hs =>
    Finset.mem_biUnion.mpr ⟨s.index, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨(s.entry, s.exit), Finset.mem_product.mpr
        ⟨mem_positionsOnR.mpr hs.1, mem_positionsOnR.mpr hs.2.1⟩, rfl⟩⟩
  have hS : ∀ j p, PositionOn P R j p → p ∈ Finset.univ.biUnion (positionsOnR P R) :=
    fun j _ hp => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, mem_positionsOnR.mpr hp⟩
  exact ⟨_, fun _ hΓ v => card_innerComponent_le hI hc hF hS hΓ v⟩

/-- **Proposition 7.15(1) "Contraction", its first sentence, by its proof** (RES-083; Paper IV
(Resources), Section 7.8, with the proof in Appendix A.6): for a finite programme `P`, a set of
symbols `R` and an inner partner set `I`, the components of the matchings of `P` have bounded size
exactly when `G_I` has no cycle. -/
theorem boundedComponents_iff [Fintype ι] (hI : PartnerSet P R I) :
    BoundedComponents P R I ↔ ¬ HasInnerCycle P R I :=
  ⟨fun hb hc => not_boundedComponents_of_hasInnerCycle hc hb,
    boundedComponents_of_not_hasInnerCycle hI⟩

end Bounded

end Matchings
end Contraction
