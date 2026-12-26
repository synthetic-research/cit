import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Ring
import TranscendentalSyntaxMathlib.Width.MarkedTrees

/-!
# Marked paths and potentials

Generic facts on the marked address trees of `Width/MarkedTrees.lean`, for the part *Gains* of the
proof of row 7 of Theorem 7.12 (RES-082) of Paper IV (Resources), Appendix A.6, "Rows 7 and 8:
marked contexts".

* **Potentials** (`gainOf_eq_sum_potential`, `gainOf_eq_zero_of_balanced`): when each edge of a
  list gains a potential at its end minus the potential at its start, the gain of the list is the
  sum, over the vertices, of the potential times the number of edges entering minus the number
  leaving; so it is `0` when as many edges enter each end of an edge as leave it. The paper splits
  the chosen edges of a closing into closed walks instead.
* **Bounded gains** (`natAbs_gainOf_chosenEdges_le`, `edgeBound`): the chosen edges of a list of
  edges gain at most the sum of bounds on the gains of the edges, in absolute value, such as the
  largest gain of each edge over its two directions.
* **One more choice** (`Marking.set`, `chosenEdges_set_perm`, `markedEdges_set_perm`): a choice
  made at a place of a record that chose nothing adds the edge chosen there, up to order; the
  empty marking (`emptyMarking`) chooses nothing.
* **Path markings** (`SlotEdge`, `slotGraph`, `exists_pathMarking`, `exists_pathMarking_valid`):
  the graph of the link edges of a marked tree joins two local vertices of addresses when a link
  edge, placed on its link, joins them in an allowed direction. A path in it, each of whose steps
  can be taken in its direction, gives a valid marking whose only source is the start of the path
  and whose only sink is its end, and whose gain is the potential at the end minus that at the
  start, when each placed edge gains the difference of a potential.

Uses, from this package: `Width/AddressTrees.lean` (`AddressTree` with `addresses`, `WellFormed` and
`WellFormed.nodup`) and `Width/MarkedTrees.lean` (`AddressTree.degree`, `AddressTree.localsAt`,
`AddressTree.markedEdges`, `AddressTree.markedGain`, `AddressTree.MarkingValid`,
`AddressTree.pairEdges`, `AddressTree.recordAt`, `AddressTree.surplusAt`,
`AddressTree.surplusCount`, `chosenEdges`, `countAt`, `endOf`, `gainOf`, `gainOf_append`,
`MarkingScheme`, `placeLink`, `placeSide`; `Marking` with `locals` and `record`; `SchemeEdge` with
`bwd`, `dst`, `fwd`, `pick` and `src`). From Mathlib: `LE.le.trans`, `le_max_left`, `le_max_right`,
`List.mem_toFinset`, `List.Nodup.filter`, `List.Perm.sum_eq`, `List.toFinset`,
`MulZeroClass.mul_zero`, `sub_self`; `Finset` with `card_le_one`, `card_sigma`, `mem_filter`,
`mem_sigma`, `sum_add_distrib`, `sum_congr`, `sum_eq_zero`, `sum_ite_eq` and `sum_sub_distrib`;
`SimpleGraph` with `Adj`, `Dart.toProd`, `fromRel`, `Reachable`, `Reachable.exists_isPath`, `Walk`,
`Walk.cons`, `Walk.cons_isPath_iff`, `Walk.darts`, `Walk.darts_cons`, `Walk.darts_nil`,
`Walk.end_mem_support`, `Walk.IsPath`, `Walk.nil`, `Walk.start_mem_support`, `Walk.support` and
`Walk.support_cons`.
-/

namespace Contraction
namespace Matchings

universe u w x y

/-! ## Potentials -/

section Potential

variable {E : Type x} [DecidableEq E]

/-- **Gains given by a potential telescope**: when each edge of `l` has its ends in `S` and gains
`pot` at its end minus `pot` at its start, the gain of `l` is the sum over `S` of `pot` times the
number of edges entering minus the number leaving. -/
theorem gainOf_eq_sum_potential (pot : E → Int) (S : Finset E) :
    ∀ {l : List (E × E × Int)}, (∀ e ∈ l, e.1 ∈ S ∧ e.2.1 ∈ S ∧ e.2.2 = pot e.2.1 - pot e.1) →
      gainOf l = ∑ v ∈ S, pot v * ((countAt true l v : Int) - countAt false l v)
  | [], _ => by simp [gainOf, countAt]
  | e :: l, h => by
    have he := h e List.mem_cons_self
    have ih := gainOf_eq_sum_potential pot S fun e' he' => h e' (List.mem_cons_of_mem e he')
    have key : ∀ v, pot v * ((countAt true (e :: l) v : Int) - countAt false (e :: l) v) =
        pot v * ((countAt true l v : Int) - countAt false l v) +
          ((if e.2.1 = v then pot v else 0) - if e.1 = v then pot v else 0) := by
      intro v
      by_cases h₁ : e.2.1 = v <;> by_cases h₂ : e.1 = v <;>
        simp [countAt, endOf, h₁, h₂] <;> ring
    rw [Finset.sum_congr rfl fun v _ => key v, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq, ← ih]
    simp only [he.1, he.2.1, ↓reduceIte, gainOf, List.map_cons, List.sum_cons, he.2.2]
    ring

/-- **A balanced list of edges given by a potential has gain `0`**: when each edge gains `pot` at
its end minus `pot` at its start, and as many edges enter each end of an edge as leave it. -/
theorem gainOf_eq_zero_of_balanced (pot : E → Int) {l : List (E × E × Int)}
    (h : ∀ e ∈ l, e.2.2 = pot e.2.1 - pot e.1)
    (hb : ∀ e ∈ l, ∀ v, v = e.1 ∨ v = e.2.1 → countAt true l v = countAt false l v) :
    gainOf l = 0 := by
  have hS : ∀ e ∈ l, e.1 ∈ (l.flatMap fun e => [e.1, e.2.1]).toFinset ∧
      e.2.1 ∈ (l.flatMap fun e => [e.1, e.2.1]).toFinset := fun e he =>
    ⟨List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, he, by simp⟩),
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, he, by simp⟩)⟩
  rw [gainOf_eq_sum_potential pot _ fun e he => ⟨(hS e he).1, (hS e he).2, h e he⟩]
  refine Finset.sum_eq_zero fun v hv => ?_
  obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
  have hv' : v = e.1 ∨ v = e.2.1 := by simpa using hv
  rw [hb e he v hv', sub_self, mul_zero]

end Potential

/-! ## Chosen edges -/

section Chosen

variable {E : Type x}

/-- The chosen edges of a list of edges with a first choice: the first edge chosen, if it is,
then the others. -/
theorem chosenEdges_cons (e : SchemeEdge E) (es : List (SchemeEdge E)) (d : Option Bool)
    (cs : List (Option Bool)) :
    chosenEdges (e :: es) (d :: cs) = (e.pick d).toList ++ chosenEdges es cs := by
  simp only [chosenEdges, List.zip_cons_cons, List.filterMap_cons]
  cases e.pick d <;> simp

/-- With no choices left, no edge is chosen. -/
theorem chosenEdges_nil_right (es : List (SchemeEdge E)) : chosenEdges es [] = [] := by
  simp [chosenEdges]

/-- Choosing nothing on each edge chooses no edge. -/
theorem chosenEdges_replicate_none :
    ∀ es : List (SchemeEdge E), chosenEdges es (List.replicate es.length none) = []
  | [] => rfl
  | e :: es => by
    rw [List.length_cons, List.replicate_succ, chosenEdges_cons, chosenEdges_replicate_none es]
    simp [SchemeEdge.pick]

/-- **The gain of the chosen edges is bounded**: when each edge `e` gains at most `c e` in
absolute value in each allowed direction, the chosen edges gain at most the sum of the `c e`. -/
theorem natAbs_gainOf_chosenEdges_le (c : SchemeEdge E → Nat) :
    ∀ {es : List (SchemeEdge E)} {cs : List (Option Bool)},
      (∀ e ∈ es, ∀ d F, e.pick d = some F → F.2.2.natAbs ≤ c e) →
        (gainOf (chosenEdges es cs)).natAbs ≤ (es.map c).sum
  | [], _, _ => by simp [chosenEdges, gainOf]
  | _ :: _, [], _ => by simp [chosenEdges, gainOf]
  | e :: es, d :: cs, h => by
    rw [chosenEdges_cons, gainOf_append, List.map_cons, List.sum_cons]
    have ih := natAbs_gainOf_chosenEdges_le c (es := es) (cs := cs)
      fun e' he' => h e' (List.mem_cons_of_mem e he')
    have h₁ : (gainOf (e.pick d).toList).natAbs ≤ c e := by
      cases hp : e.pick d with
      | none => simp [gainOf]
      | some F => simpa [gainOf] using h e List.mem_cons_self d F hp
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h₁ ih)

/-- **The largest gain of an edge**, in absolute value, over its two directions. -/
def edgeBound (e : SchemeEdge E) : Nat :=
  max (e.fwd.getD 0).natAbs (e.bwd.getD 0).natAbs

/-- An edge chosen in a direction gains at most its largest gain, in absolute value. -/
theorem natAbs_le_edgeBound {e : SchemeEdge E} {d : Option Bool} {F : E × E × Int}
    (h : e.pick d = some F) : F.2.2.natAbs ≤ edgeBound e := by
  match d, h with
  | some true, h =>
    simp only [SchemeEdge.pick] at h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    show k.natAbs ≤ max (e.fwd.getD 0).natAbs (e.bwd.getD 0).natAbs
    rw [hk]
    exact le_max_left _ _
  | some false, h =>
    simp only [SchemeEdge.pick] at h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    show k.natAbs ≤ max (e.fwd.getD 0).natAbs (e.bwd.getD 0).natAbs
    rw [hk]
    exact le_max_right _ _
  | none, h => exact absurd h (by simp [SchemeEdge.pick])

/-- The ends of an edge chosen in a direction are the ends of the edge. -/
theorem pick_ends {e : SchemeEdge E} {d : Option Bool} {F : E × E × Int}
    (h : e.pick d = some F) : (F.1 = e.src ∨ F.1 = e.dst) ∧ (F.2.1 = e.src ∨ F.2.1 = e.dst) := by
  match d, h with
  | some true, h =>
    simp only [SchemeEdge.pick] at h
    obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨Or.inl rfl, Or.inr rfl⟩
  | some false, h =>
    simp only [SchemeEdge.pick] at h
    obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨Or.inr rfl, Or.inl rfl⟩
  | none, h => exact absurd h (by simp [SchemeEdge.pick])

/-- **Choosing at a place that chose nothing adds one edge**: when the choice at the place `i` is
`none`, setting it to `d` adds the edge at `i` chosen in the direction `d`, up to order. -/
theorem chosenEdges_set_perm (d : Option Bool) :
    ∀ {es : List (SchemeEdge E)} {cs : List (Option Bool)} {i : Nat} {e : SchemeEdge E},
      es[i]? = some e → cs[i]? = some none →
        (chosenEdges es (cs.set i d)).Perm (chosenEdges es cs ++ (e.pick d).toList)
  | [], _, _, _, he, _ => by simp at he
  | _ :: _, [], _, _, _, hc => by simp at hc
  | e₀ :: es, c :: cs, 0, e, he, hc => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he hc
    subst he hc
    rw [List.set_cons_zero, chosenEdges_cons, chosenEdges_cons]
    simp only [SchemeEdge.pick, Option.toList, List.nil_append]
    exact List.perm_append_comm
  | e₀ :: es, c :: cs, i + 1, e, he, hc => by
    simp only [List.getElem?_cons_succ] at he hc
    rw [List.set_cons_succ, chosenEdges_cons, chosenEdges_cons, List.append_assoc]
    exact (chosenEdges_set_perm d he hc).append_left _

end Chosen

/-! ## Changing one block -/

section Blocks

variable {β : Type x} {γ : Type y}

/-- Blocks that agree on a list give the same blocks. -/
theorem flatMap_eq_of_forall {f g : β → List γ} :
    ∀ {l : List β}, (∀ b ∈ l, g b = f b) → l.flatMap g = l.flatMap f
  | [], _ => rfl
  | b :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h b List.mem_cons_self,
      flatMap_eq_of_forall fun b' hb' => h b' (List.mem_cons_of_mem b hb')]

/-- **Changing one block**: over a list without repeats holding `a`, when `g` is `f` except at `a`,
where it is `f a` and `extra`, up to order, the blocks of `g` are those of `f` and `extra`, up to
order. -/
theorem flatMap_perm_of_one {f g : β → List γ} {a : β} {extra : List γ}
    (hga : (g a).Perm (f a ++ extra)) :
    ∀ {l : List β}, l.Nodup → a ∈ l → (∀ b ∈ l, b ≠ a → g b = f b) →
      (l.flatMap g).Perm (l.flatMap f ++ extra)
  | [], _, ha, _ => absurd ha List.not_mem_nil
  | b :: l, hl, ha, hfg => by
    classical
    rw [List.flatMap_cons, List.flatMap_cons]
    have hl' := List.nodup_cons.mp hl
    by_cases hb : b = a
    · subst hb
      rw [flatMap_eq_of_forall fun b' hb' =>
        hfg b' (List.mem_cons_of_mem _ hb') fun e => hl'.1 (e ▸ hb')]
      refine (hga.append_right _).trans ?_
      rw [List.append_assoc, List.append_assoc]
      exact List.perm_append_comm.append_left _
    · rw [hfg b List.mem_cons_self hb, List.append_assoc]
      exact (flatMap_perm_of_one hga hl'.2 ((List.mem_cons.mp ha).resolve_left (Ne.symm hb))
        fun b' hb' => hfg b' (List.mem_cons_of_mem _ hb')).append_left _

end Blocks

/-! ## One more choice in a marking -/

/-- **The marking `m` with the choice `d` at the place `i` of the record of `a`.** -/
def Marking.set {α : Type w} [DecidableEq α] (m : Marking α) (a : List α) (i : Nat)
    (d : Option Bool) : Marking α where
  record c := if c = a then (m.record c).set i d else m.record c
  locals := m.locals

namespace AddressTree

variable {ι : Type u} {α : Type w} {V : Type x} [DecidableEq α] [DecidableEq V]
  {K : MarkingScheme ι V} {T : AddressTree ι α} {m : Marking α}

omit [DecidableEq V] in
/-- **A choice at a place of a record that chose nothing adds the edge chosen there**: the chosen
edges of the tree gain the link edge at the place `i` of the link of `a`, chosen in the direction
`d` and placed on the link, up to order. -/
theorem markedEdges_set_perm (hT : T.addresses.Nodup) {a : List α} (ha : a ∈ T.addresses)
    (ha₀ : a ≠ []) {i : Nat} {e : SchemeEdge (Bool × V)} (he : (T.pairEdges K a)[i]? = some e)
    (hc : (m.record a)[i]? = some none) (d : Option Bool) :
    (T.markedEdges K (m.set a i d)).Perm
      (T.markedEdges K m ++ ((e.pick d).map (placeLink a.tail a)).toList) := by
  have hloc : ∀ c, T.localsAt K (m.set a i d) c = T.localsAt K m c := fun _ => rfl
  unfold markedEdges
  simp only [hloc]
  rw [List.append_assoc]
  refine List.Perm.append_left _ (flatMap_perm_of_one ?_ (hT.filter _)
    (List.mem_filter.mpr ⟨ha, decide_eq_true ha₀⟩) fun c _ hc' => ?_)
  · have hr : T.recordAt K (m.set a i d) a =
        chosenEdges (T.pairEdges K a) ((m.record a).set i d) := by
      simp [recordAt, Marking.set]
    rw [hr, Option.toList_map, ← List.map_append]
    exact (chosenEdges_set_perm d he hc).map _
  · simp [recordAt, Marking.set, hc']

/-- **The empty marking**: no choice on any link edge or local edge; the record of each address
has one `none` for each link edge of its link. -/
def emptyMarking (K : MarkingScheme ι V) (T : AddressTree ι α) : Marking α where
  record a := List.replicate (T.pairEdges K a).length none
  locals _ := []

omit [DecidableEq α] [DecidableEq V] in
/-- The empty marking chooses no edge. -/
theorem markedEdges_emptyMarking : T.markedEdges K (emptyMarking K T) = [] := by
  have h₁ : ∀ c, T.localsAt K (emptyMarking K T) c = [] := fun c => chosenEdges_nil_right _
  have h₂ : ∀ c, T.recordAt K (emptyMarking K T) c = [] := fun c =>
    chosenEdges_replicate_none _
  simp [markedEdges, h₁, h₂]

/-! ## Path markings -/

/-- **A placed link edge**: the link edge at the place `i` of the list of the link of the address
`a` other than the root to its parent, chosen in the direction `d` and placed on the link, is `E`.
-/
def SlotEdge (K : MarkingScheme ι V) (T : AddressTree ι α) (a : List α) (i : Nat) (d : Bool)
    (E : (List α × V) × (List α × V) × Int) : Prop :=
  a ∈ T.addresses ∧ a ≠ [] ∧ ∃ e, (T.pairEdges K a)[i]? = some e ∧
    (e.pick (some d)).map (placeLink a.tail a) = some E

/-- **The graph of the link edges** of a marked tree: two local vertices of addresses are adjacent
when a link edge, placed on its link, joins them in an allowed direction. -/
def slotGraph (K : MarkingScheme ι V) (T : AddressTree ι α) : SimpleGraph (List α × V) :=
  SimpleGraph.fromRel fun v v' => ∃ a i d k, T.SlotEdge K a i d (v, v', k)

omit [DecidableEq α] [DecidableEq V] in
/-- The ends of a placed link edge are the placed ends of the link edge. -/
theorem ends_of_pick {e : SchemeEdge (Bool × V)} {b a : List α} {d : Bool} {v v' : List α × V}
    {k : Int} (h : (e.pick (some d)).map (placeLink b a) = some (v, v', k)) :
    (v = placeSide b a e.src ∧ v' = placeSide b a e.dst) ∨
      (v = placeSide b a e.dst ∧ v' = placeSide b a e.src) := by
  cases d
  · right
    simp only [SchemeEdge.pick, Option.map_map, Option.map_eq_some_iff, Function.comp_apply,
      placeLink, Prod.mk.injEq] at h
    obtain ⟨_, -, h₁, h₂, -⟩ := h
    exact ⟨h₁.symm, h₂.symm⟩
  · left
    simp only [SchemeEdge.pick, Option.map_map, Option.map_eq_some_iff, Function.comp_apply,
      placeLink, Prod.mk.injEq] at h
    obtain ⟨_, -, h₁, h₂, -⟩ := h
    exact ⟨h₁.symm, h₂.symm⟩

omit [DecidableEq α] [DecidableEq V] in
/-- **A path gives a marking**: for a path in the graph of the link edges, each of whose
adjacencies can be taken in the direction of the path, a marking that chooses, for each step of
the path, a link edge placed along it. Its records have one choice for each link edge; a choice
that is made is in an allowed direction, along a link edge whose placed ends lie on the path; and
its chosen edges are, up to order, placed link edges `l`, one for each step of the path. -/
theorem exists_pathMarking (hT : T.addresses.Nodup)
    (hdir : ∀ v v', (T.slotGraph K).Adj v v' → ∃ a i d k, T.SlotEdge K a i d (v, v', k))
    {y₀ y₁ : List α × V} (p : (T.slotGraph K).Walk y₀ y₁) (hp : p.IsPath) :
    ∃ (m : Marking α) (l : List ((List α × V) × (List α × V) × Int)),
      (∀ a, (m.record a).length = (T.pairEdges K a).length) ∧
      (∀ (a : List α) (i : Nat) (e : SchemeEdge (Bool × V)) (d : Bool),
        (T.pairEdges K a)[i]? = some e → (m.record a)[i]? = some (some d) →
        e.pick (some d) ≠ none ∧ placeSide a.tail a e.src ∈ p.support ∧
          placeSide a.tail a e.dst ∈ p.support) ∧
      (T.markedEdges K m).Perm l ∧
      l.map (fun E => (E.1, E.2.1)) = p.darts.map (fun dd => dd.toProd) ∧
      ∀ E ∈ l, ∃ a i d, T.SlotEdge K a i d E := by
  classical
  induction p with
  | nil =>
    refine ⟨emptyMarking K T, [], fun a => by simp [emptyMarking], ?_, ?_, rfl,
      fun E hE => absurd hE List.not_mem_nil⟩
    · intro a i e d _ hc
      simp [emptyMarking, List.getElem?_replicate] at hc
    · simp [markedEdges_emptyMarking]
  | @cons u v w h p ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    obtain ⟨m, l, hlen, hsupp, hperm, hmap, hslot⟩ := ih hp.1
    obtain ⟨a, i, d, k, ha, ha₀, e, he, hE⟩ := hdir u v h
    have hends := ends_of_pick hE
    have hi : i < (m.record a).length := by
      rw [hlen a]
      exact (List.getElem?_eq_some_iff.mp he).1
    have hc : (m.record a)[i]? = some none := by
      rcases hm : (m.record a)[i]? with _ | c
      · exact absurd hm (by rw [List.getElem?_eq_none_iff]; omega)
      · rcases c with _ | d'
        · rfl
        · obtain ⟨-, h₁, h₂⟩ := hsupp a i e d' he hm
          exact absurd (by rcases hends with ⟨h₃, -⟩ | ⟨h₃, -⟩ <;> rwa [h₃]) hp.2
    have hpick : e.pick (some d) ≠ none := by
      intro h0
      rw [h0] at hE
      cases hE
    refine ⟨m.set a i (some d), (u, v, k) :: l, fun c => ?_, fun c j e' d' he' hc' => ?_, ?_,
      ?_, ?_⟩
    · simp only [Marking.set]
      split
      · rw [List.length_set]
        exact hlen c
      · exact hlen c
    · have hvs : v ∈ (SimpleGraph.Walk.cons h p).support :=
        List.mem_cons_of_mem _ p.start_mem_support
      have hus : u ∈ (SimpleGraph.Walk.cons h p).support := List.mem_cons_self
      simp only [Marking.set] at hc'
      split at hc'
      · rename_i hca
        subst hca
        by_cases hij : j = i
        · subst hij
          rw [List.getElem?_set_self hi, Option.some.injEq, Option.some.injEq] at hc'
          subst hc'
          rw [he, Option.some.injEq] at he'
          subst he'
          refine ⟨hpick, ?_, ?_⟩ <;> rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
            first | (rw [← h₁]; exact hus) | (rw [← h₂]; exact hvs)
        · rw [List.getElem?_set_ne (Ne.symm hij)] at hc'
          obtain ⟨h₀, h₁, h₂⟩ := hsupp c j e' d' he' hc'
          exact ⟨h₀, List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂⟩
      · obtain ⟨h₀, h₁, h₂⟩ := hsupp c j e' d' he' hc'
        exact ⟨h₀, List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂⟩
    · refine (markedEdges_set_perm hT ha ha₀ he hc (some d)).trans ?_
      rw [hE, Option.toList_some]
      exact ((hperm.append_right _).trans (List.perm_append_singleton _ _))
    · simp [hmap]
    · intro E hE'
      rcases List.mem_cons.mp hE' with rfl | hE'
      · exact ⟨a, i, d, ha, ha₀, e, he, hE⟩
      · exact hslot E hE'

end AddressTree

/-! ## Steps of a path -/

section Steps

variable {W : Type x} [DecidableEq W] {G : SimpleGraph W}

/-- **In a path, each vertex but the end starts one step**, and no other vertex starts one. -/
theorem countP_darts_fst :
    ∀ {y₀ y₁ : W} (p : G.Walk y₀ y₁), p.IsPath → ∀ v : W,
      (p.darts.map fun dd => dd.toProd).countP (fun q => q.1 = v) =
        if v ∈ p.support ∧ v ≠ y₁ then 1 else 0
  | _, _, .nil, _, v => by simp
  | u, w, .cons (v := v') h p, hp, v => by
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have ih := countP_darts_fst p hp.1 v
    have hend := p.end_mem_support
    rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.countP_cons, ih,
      SimpleGraph.Walk.support_cons]
    by_cases hv : u = v
    · subst hv
      have hne : u ≠ w := fun e => hp.2 (e ▸ hend)
      simp [hp.2, hne]
    · simp [hv, Ne.symm hv]

/-- **In a path, each vertex but the start ends one step**, and no other vertex ends one. -/
theorem countP_darts_snd :
    ∀ {y₀ y₁ : W} (p : G.Walk y₀ y₁), p.IsPath → ∀ v : W,
      (p.darts.map fun dd => dd.toProd).countP (fun q => q.2 = v) =
        if v ∈ p.support ∧ v ≠ y₀ then 1 else 0
  | _, _, .nil, _, v => by simp
  | u, w, .cons (v := v') h p, hp, v => by
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have ih := countP_darts_snd p hp.1 v
    have hstart := p.start_mem_support
    rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.countP_cons, ih,
      SimpleGraph.Walk.support_cons]
    have hne : v' ≠ u := fun e => hp.2 (e ▸ hstart)
    by_cases hv : v' = v
    · subst hv
      simp [hstart, hne]
    · by_cases hu : v = u
      · subst hu
        simp [hp.2, hv]
      · simp [hv, hu, Ne.symm hv]

omit [DecidableEq W] in
/-- **The gain along a path telescopes**: placed edges, one for each step, each gaining `pot` at
its end minus `pot` at its start, gain `pot` at the end of the path minus `pot` at its start. -/
theorem gainOf_of_darts (pot : W → Int) :
    ∀ {y₀ y₁ : W} (p : G.Walk y₀ y₁) (l : List (W × W × Int)),
      l.map (fun E => (E.1, E.2.1)) = p.darts.map (fun dd => dd.toProd) →
        (∀ E ∈ l, E.2.2 = pot E.2.1 - pot E.1) → gainOf l = pot y₁ - pot y₀
  | _, _, .nil, l, hmap, _ => by
    simp only [SimpleGraph.Walk.darts_nil, List.map_nil, List.map_eq_nil_iff] at hmap
    subst hmap
    simp [gainOf]
  | _, _, .cons h p, l, hmap, hg => by
    cases l with
    | nil => simp at hmap
    | cons E l =>
      simp only [List.map_cons, SimpleGraph.Walk.darts_cons, List.cons.injEq,
        Prod.mk.injEq] at hmap
      obtain ⟨⟨h₁, h₂⟩, hmap⟩ := hmap
      have ih := gainOf_of_darts pot p l hmap fun E' hE' => hg E' (List.mem_cons_of_mem E hE')
      have hE := hg E List.mem_cons_self
      simp only [gainOf, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, hE, h₁, h₂]
      ring

end Steps

namespace AddressTree

variable {ι : Type u} {α : Type w} {V : Type x} [DecidableEq α] [DecidableEq V]
  {K : MarkingScheme ι V} {T : AddressTree ι α}

/-- **A path is a valid marking from its start to its end**: in a well-formed tree, for a path
between two local vertices in the graph of the link edges, each of whose adjacencies can
be taken in its direction, some marking is valid, has its start as its only source and its end as
its only sink, has records of one choice for each link edge, and gains `pot` at the end minus `pot`
at the start, when each placed link edge gains `pot` at its end minus `pot` at its start. -/
theorem exists_pathMarking_valid (hT : T.WellFormed)
    (hdir : ∀ v v', (T.slotGraph K).Adj v v' → ∃ a i d k, T.SlotEdge K a i d (v, v', k))
    (pot : List α × V → Int) (hpot : ∀ a i d E, T.SlotEdge K a i d E → E.2.2 = pot E.2.1 - pot E.1)
    {y₀ y₁ : List α × V} (hr : (T.slotGraph K).Reachable y₀ y₁) :
    ∃ m : Marking α, T.MarkingValid K m ∧ (∀ s, T.surplusCount K m s T.addresses.toFinset ≤ 1) ∧
      T.markedGain K m = pot y₁ - pot y₀ ∧ ∀ a, (m.record a).length = (T.pairEdges K a).length := by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  obtain ⟨m, l, hlen, hsupp, hperm, hmap, hslot⟩ := exists_pathMarking hT.nodup hdir p hp
  have hdeg₀ : ∀ a v, T.degree K m false a v =
      (p.darts.map fun dd => dd.toProd).countP (fun q => q.1 = (a, v)) := by
    intro a v
    unfold degree countAt
    rw [hperm.countP_eq, ← hmap, List.countP_map]
    rfl
  have hdeg₁ : ∀ a v, T.degree K m true a v =
      (p.darts.map fun dd => dd.toProd).countP (fun q => q.2 = (a, v)) := by
    intro a v
    unfold degree countAt
    rw [hperm.countP_eq, ← hmap, List.countP_map]
    rfl
  have hsurp : ∀ s a v, v ∈ T.surplusAt K m s a → (a, v) = (if s then y₁ else y₀) := by
    intro s a v hv
    cases s
    · simp only [surplusAt, Finset.mem_filter, Bool.not_false, hdeg₀, hdeg₁,
        countP_darts_fst p hp, countP_darts_snd p hp] at hv
      show (a, v) = y₀
      obtain ⟨-, hv⟩ := hv
      split_ifs at hv with h₁ h₂ <;> try omega
      exact Classical.byContradiction fun hc => h₂ ⟨h₁.1, hc⟩
    · simp only [surplusAt, Finset.mem_filter, Bool.not_true, hdeg₀, hdeg₁,
        countP_darts_fst p hp, countP_darts_snd p hp] at hv
      show (a, v) = y₁
      obtain ⟨-, hv⟩ := hv
      split_ifs at hv with h₁ h₂ <;> try omega
      exact Classical.byContradiction fun hc => h₂ ⟨h₁.1, hc⟩
  refine ⟨m, ⟨fun a _ _ => hlen a, fun a _ _ q hq => ?_, fun a _ v _ s => ?_⟩, fun s => ?_, ?_,
    hlen⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨h₁, h₂⟩ := List.getElem?_zip_eq_some.mp hj
    rcases hq2 : q.2 with _ | d
    · exact Or.inl rfl
    · rw [hq2] at h₂
      exact Or.inr (hsupp a j q.1 d h₁ h₂).1
  · cases s
    · rw [hdeg₀, countP_darts_fst p hp]
      split <;> omega
    · rw [hdeg₁, countP_darts_snd p hp]
      split <;> omega
  · unfold surplusCount
    rw [← Finset.card_sigma]
    refine Finset.card_le_one.mpr fun x hx x' hx' => ?_
    simp only [Finset.mem_sigma] at hx hx'
    have e₁ := hsurp s x.1 x.2 hx.2
    have e₂ := hsurp s x'.1 x'.2 hx'.2
    rw [← e₂] at e₁
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e₁
    exact Sigma.ext h₁ (heq_of_eq h₂)
  · have hg : T.markedGain K m = gainOf l := by
      unfold markedGain gainOf
      exact (hperm.map _).sum_eq
    rw [hg]
    exact gainOf_of_darts pot p l hmap fun E hE => by
      obtain ⟨a, i, d, hs⟩ := hslot E hE
      exact hpot a i d E hs

end AddressTree

end Matchings
end Contraction
