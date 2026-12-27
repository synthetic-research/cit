import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TranscendentalSyntaxMathlib.Width.MarkedPaths

/-!
# Marked chains

Generic facts on the marked address trees of `Width/MarkedTrees.lean`, for the proof of row 8 of
Theorem 7.12 (RES-082) of Paper IV (Resources), Appendix A.6, "Rows 7 and 8: marked contexts":
the facts of `Width/MarkedPaths.lean` for paths of local edges and link edges, with any gains,
some edges being allowed in one direction only.

* **Bounded gains given by a potential** (`gainOf_le_gainOf_map`, `gainOf_le_zero_of_balanced`):
  when each edge of a list gains at most a potential at its end minus the potential at its start,
  and as many edges enter each end of an edge as leave it, the gain of the list is at most `0`.
* **One more local choice** (`Marking.setLocal`, `markedEdges_setLocal_perm`): a choice made at a
  place of the local edges of an address that chose nothing adds the edge chosen there, up to
  order; the full empty marking (`fullEmptyMarking`) chooses nothing and has a place for each local
  edge.
* **Placed edges** (`LocalEdge`, `PlacedEdge`): a local edge placed at its address, or a link edge
  placed on its link (`SlotEdge`), chosen in an allowed direction.
* **Walk markings** (`exists_walkMarking`, `exists_walkMarking_valid`): a path, in any graph on
  the local vertices of the addresses, each of whose steps is a placed edge taken in its
  direction, gives a valid marking whose only source is the start of the path and whose only sink
  is its end; its chosen edges are, up to order, one placed edge for each step of the path, so
  that its gain is the sum of the gains of the steps (`gainOf_eq_sum_of_ends`).
* **Gains of addresses** (`natAbs_ownGain_le`, `natAbs_markedGain_le_of_own`): an address gains at
  most the sum of the largest gains of the local edges of its index and of the link edges of its
  link, and a marked tree at most its number of addresses times a bound on these.

Uses, from this package: `Width/AddressTrees.lean` (`AddressTree` with `addresses`, `label`,
`WellFormed` and `WellFormed.nodup`), `Width/MarkedPaths.lean` (`AddressTree.ends_of_pick`,
`AddressTree.markedEdges_set_perm`, `AddressTree.SlotEdge`, `chosenEdges_replicate_none`,
`chosenEdges_set_perm`, `countP_darts_fst`, `countP_darts_snd`, `edgeBound`, `flatMap_perm_of_one`,
`gainOf_eq_zero_of_balanced`, `Marking.set`, `natAbs_gainOf_chosenEdges_le` and
`natAbs_le_edgeBound`) and `Width/MarkedTrees.lean` (`AddressTree.degree`, `AddressTree.localsAt`,
`AddressTree.markedEdges`, `AddressTree.markedGain`, `AddressTree.markedGain_eq`,
`AddressTree.MarkingValid`, `AddressTree.ownGain`, `AddressTree.pairEdges`, `AddressTree.recordAt`,
`AddressTree.surplusAt`, `AddressTree.surplusCount`, `chosenEdges`, `countAt`, `gainOf`,
`MarkingScheme`, `MarkingScheme.localEdges`, `placeLocal`, `placeSide`; `Marking` with `locals` and
`record`; `SchemeEdge` with `dst`, `pick` and `src`). From Mathlib: `Eq.le`, `Finset.card`,
`Finset.card_le_one`, `Finset.card_sigma`, `Finset.mem_filter`, `Finset.mem_sigma`,
`Finset.sum_const`, `Finset.sum_le_sum`, `Int.natAbs_sum_le`, `LE.le.trans`, `le_refl`,
`List.mem_toFinset`, `List.Perm.sum_eq`, `List.toFinset`, `List.toFinset_card_le`, `smul_eq_mul`;
`SimpleGraph` with `Dart.toProd`, `Walk`, `Walk.cons`, `Walk.cons_isPath_iff`, `Walk.darts`,
`Walk.darts_cons`, `Walk.IsPath`, `Walk.nil`, `Walk.start_mem_support` and `Walk.support`.
-/

namespace Contraction
namespace Matchings

universe u w x

/-! ## Potentials as bounds -/

section Potential

variable {E : Type x}

/-- **Gains bounded by a potential**: when each edge of `l` gains at most `pot` at its end minus
`pot` at its start, `l` gains at most as much as its edges with these differences as gains. -/
theorem gainOf_le_gainOf_map (pot : E → Int) :
    ∀ {l : List (E × E × Int)}, (∀ e ∈ l, e.2.2 ≤ pot e.2.1 - pot e.1) →
      gainOf l ≤ gainOf (l.map fun e => (e.1, e.2.1, pot e.2.1 - pot e.1))
  | [], _ => le_refl _
  | e :: l, h => by
    have ih := gainOf_le_gainOf_map pot fun e' he' => h e' (List.mem_cons_of_mem e he')
    have he := h e List.mem_cons_self
    simp only [gainOf, List.map_cons, List.sum_cons] at ih ⊢
    omega

variable [DecidableEq E]

/-- **A balanced list of edges with gains bounded by a potential has gain at most `0`**: when each
edge gains at most `pot` at its end minus `pot` at its start, and as many edges enter each end of
an edge as leave it. -/
theorem gainOf_le_zero_of_balanced (pot : E → Int) {l : List (E × E × Int)}
    (h : ∀ e ∈ l, e.2.2 ≤ pot e.2.1 - pot e.1)
    (hb : ∀ e ∈ l, ∀ v, v = e.1 ∨ v = e.2.1 → countAt true l v = countAt false l v) :
    gainOf l ≤ 0 := by
  have hc : ∀ s v, countAt s (l.map fun e => (e.1, e.2.1, pot e.2.1 - pot e.1)) v =
      countAt s l v := by
    intro s v
    unfold countAt
    rw [List.countP_map]
    cases s <;> rfl
  have h0 : gainOf (l.map fun e => (e.1, e.2.1, pot e.2.1 - pot e.1)) = 0 := by
    refine gainOf_eq_zero_of_balanced pot (fun e he => ?_) fun e he v hv => ?_
    · obtain ⟨e', -, rfl⟩ := List.mem_map.mp he
      rfl
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      rw [hc, hc]
      exact hb e' he' v hv
  exact (gainOf_le_gainOf_map pot h).trans h0.le

end Potential

/-- **The gain of edges given by their ends**: when each edge of `l` gains `g` of its two ends,
the gain of `l` is the sum of `g` over the pairs of ends. -/
theorem gainOf_eq_sum_of_ends {E : Type x} (g : E → E → Int) :
    ∀ {l : List (E × E × Int)}, (∀ e ∈ l, e.2.2 = g e.1 e.2.1) →
      gainOf l = ((l.map fun e => (e.1, e.2.1)).map fun q => g q.1 q.2).sum
  | [], _ => rfl
  | e :: l, h => by
    have ih := gainOf_eq_sum_of_ends g fun e' he' => h e' (List.mem_cons_of_mem e he')
    simp only [gainOf, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, h e List.mem_cons_self]

/-! ## One more local choice -/

/-- **The marking `m` with the choice `d` at the place `i` of the local edges of `a`.** -/
def Marking.setLocal {α : Type w} [DecidableEq α] (m : Marking α) (a : List α) (i : Nat)
    (d : Option Bool) : Marking α where
  record := m.record
  locals c := if c = a then (m.locals c).set i d else m.locals c

namespace AddressTree

variable {ι : Type u} {α : Type w} {V : Type x} [DecidableEq α] [DecidableEq V]
  {K : MarkingScheme ι V} {T : AddressTree ι α} {m : Marking α}

omit [DecidableEq V] in
/-- **A local choice at a place that chose nothing adds the edge chosen there**: the chosen edges
of the tree gain the local edge at the place `i` of the index of `a`, chosen in the direction `d`
and placed at `a`, up to order. -/
theorem markedEdges_setLocal_perm (hT : T.addresses.Nodup) {a : List α} (ha : a ∈ T.addresses)
    {i : Nat} {e : SchemeEdge V} (he : (K.localEdges (T.label a))[i]? = some e)
    (hc : (m.locals a)[i]? = some none) (d : Option Bool) :
    (T.markedEdges K (m.setLocal a i d)).Perm
      (T.markedEdges K m ++ ((e.pick d).map (placeLocal a)).toList) := by
  have hrec : ∀ c, T.recordAt K (m.setLocal a i d) c = T.recordAt K m c := fun _ => rfl
  have hloc : (T.addresses.flatMap fun c => (T.localsAt K (m.setLocal a i d) c).map
      (placeLocal c)).Perm ((T.addresses.flatMap fun c => (T.localsAt K m c).map
        (placeLocal c)) ++ ((e.pick d).map (placeLocal a)).toList) := by
    refine flatMap_perm_of_one ?_ hT ha fun c _ hc' => ?_
    · have hl : T.localsAt K (m.setLocal a i d) a =
          chosenEdges (K.localEdges (T.label a)) ((m.locals a).set i d) := by
        simp [localsAt, Marking.setLocal]
      rw [hl, Option.toList_map, ← List.map_append]
      exact (chosenEdges_set_perm d he hc).map _
    · simp [localsAt, Marking.setLocal, hc']
  unfold markedEdges
  simp only [hrec]
  refine (hloc.append_right _).trans ?_
  rw [List.append_assoc, List.append_assoc]
  exact List.perm_append_comm.append_left _

/-- **The full empty marking**: no choice on any link edge or local edge; the record of each
address has one `none` for each link edge of its link, and its local choices one `none` for each
local edge of its index. -/
def fullEmptyMarking (K : MarkingScheme ι V) (T : AddressTree ι α) : Marking α where
  record a := List.replicate (T.pairEdges K a).length none
  locals a := List.replicate (K.localEdges (T.label a)).length none

omit [DecidableEq α] [DecidableEq V] in
/-- The full empty marking chooses no edge. -/
theorem markedEdges_fullEmptyMarking : T.markedEdges K (fullEmptyMarking K T) = [] := by
  have h₁ : ∀ c, T.localsAt K (fullEmptyMarking K T) c = [] := fun _ =>
    chosenEdges_replicate_none _
  have h₂ : ∀ c, T.recordAt K (fullEmptyMarking K T) c = [] := fun _ =>
    chosenEdges_replicate_none _
  simp [markedEdges, h₁, h₂]

/-! ## Placed edges -/

/-- **A placed local edge**: the local edge at the place `i` of the list of the index of the
address `a`, chosen in the direction `d` and placed at `a`, is `E`. -/
def LocalEdge (K : MarkingScheme ι V) (T : AddressTree ι α) (a : List α) (i : Nat) (d : Bool)
    (E : (List α × V) × (List α × V) × Int) : Prop :=
  a ∈ T.addresses ∧ ∃ e, (K.localEdges (T.label a))[i]? = some e ∧
    (e.pick (some d)).map (placeLocal a) = some E

/-- **A placed edge** of a marked tree: a local edge placed at its address, or a link edge placed
on its link, chosen in an allowed direction. -/
def PlacedEdge (K : MarkingScheme ι V) (T : AddressTree ι α)
    (E : (List α × V) × (List α × V) × Int) : Prop :=
  (∃ a i d, T.SlotEdge K a i d E) ∨ ∃ a i d, T.LocalEdge K a i d E

omit [DecidableEq α] [DecidableEq V] in
/-- The ends of a placed local edge are the ends of the local edge, at its address. -/
theorem ends_of_pick_local {e : SchemeEdge V} {a : List α} {d : Bool} {v v' : List α × V}
    {k : Int} (h : (e.pick (some d)).map (placeLocal a) = some (v, v', k)) :
    (v = (a, e.src) ∧ v' = (a, e.dst)) ∨ (v = (a, e.dst) ∧ v' = (a, e.src)) := by
  cases d
  · right
    simp only [SchemeEdge.pick, Option.map_map, Option.map_eq_some_iff, Function.comp_apply,
      placeLocal, Prod.mk.injEq] at h
    obtain ⟨_, -, h₁, h₂, -⟩ := h
    exact ⟨h₁.symm, h₂.symm⟩
  · left
    simp only [SchemeEdge.pick, Option.map_map, Option.map_eq_some_iff, Function.comp_apply,
      placeLocal, Prod.mk.injEq] at h
    obtain ⟨_, -, h₁, h₂, -⟩ := h
    exact ⟨h₁.symm, h₂.symm⟩

/-! ## Walk markings -/

omit [DecidableEq α] [DecidableEq V] in
/-- **A path gives a marking**: for a path in any graph on the local vertices, each of whose steps
is a placed edge taken in its direction, a marking that chooses, for each step, a placed edge
along it. Its records and its local choices have one choice for each edge; a choice that is made
is in an allowed direction, along an edge whose placed ends lie on the path; and its chosen edges
are, up to order, placed edges `l`, one for each step of the path. -/
theorem exists_walkMarking (hT : T.addresses.Nodup) {G : SimpleGraph (List α × V)}
    {y₀ y₁ : List α × V} (p : G.Walk y₀ y₁) (hp : p.IsPath)
    (hdir : ∀ dd ∈ p.darts, ∃ k, T.PlacedEdge K (dd.fst, dd.snd, k)) :
    ∃ (m : Marking α) (l : List ((List α × V) × (List α × V) × Int)),
      (∀ a, (m.record a).length = (T.pairEdges K a).length) ∧
      (∀ a, (m.locals a).length = (K.localEdges (T.label a)).length) ∧
      (∀ (a : List α) (i : Nat) (e : SchemeEdge (Bool × V)) (d : Bool),
        (T.pairEdges K a)[i]? = some e → (m.record a)[i]? = some (some d) →
        e.pick (some d) ≠ none ∧ placeSide a.tail a e.src ∈ p.support ∧
          placeSide a.tail a e.dst ∈ p.support) ∧
      (∀ (a : List α) (i : Nat) (e : SchemeEdge V) (d : Bool),
        (K.localEdges (T.label a))[i]? = some e → (m.locals a)[i]? = some (some d) →
        (a, e.src) ∈ p.support ∧ (a, e.dst) ∈ p.support) ∧
      (T.markedEdges K m).Perm l ∧
      l.map (fun E => (E.1, E.2.1)) = p.darts.map (fun dd => dd.toProd) ∧
      ∀ E ∈ l, T.PlacedEdge K E := by
  classical
  induction p with
  | nil =>
    refine ⟨fullEmptyMarking K T, [], fun a => by simp [fullEmptyMarking],
      fun a => by simp [fullEmptyMarking], ?_, ?_, ?_, rfl, fun E hE => absurd hE List.not_mem_nil⟩
    · intro a i e d _ hc
      simp [fullEmptyMarking, List.getElem?_replicate] at hc
    · intro a i e d _ hc
      simp [fullEmptyMarking, List.getElem?_replicate] at hc
    · simp [markedEdges_fullEmptyMarking]
  | @cons u v w h p ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have hdir' : ∀ dd ∈ p.darts, ∃ k, T.PlacedEdge K (dd.fst, dd.snd, k) :=
      fun dd hd => hdir dd (by rw [SimpleGraph.Walk.darts_cons]; exact List.mem_cons_of_mem _ hd)
    obtain ⟨m, l, hlen, hlenL, hsupp, hsuppL, hperm, hmap, hplaced⟩ := ih hp.1 hdir'
    obtain ⟨k, hk⟩ : ∃ k, T.PlacedEdge K (u, v, k) :=
      hdir ⟨(u, v), h⟩ (by rw [SimpleGraph.Walk.darts_cons]; exact List.mem_cons_self)
    have hvs : v ∈ (SimpleGraph.Walk.cons h p).support :=
      List.mem_cons_of_mem _ p.start_mem_support
    have hus : u ∈ (SimpleGraph.Walk.cons h p).support := List.mem_cons_self
    rcases hk with ⟨a, i, d, ha, ha₀, e, he, hE⟩ | ⟨a, i, d, ha, e, he, hE⟩
    · have hends := ends_of_pick hE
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
      refine ⟨m.set a i (some d), (u, v, k) :: l, fun c => ?_, hlenL, fun c j e' d' he' hc' => ?_,
        fun c j e' d' he' hc' => ?_, ?_, ?_, ?_⟩
      · simp only [Marking.set]
        split
        · rw [List.length_set]
          exact hlen c
        · exact hlen c
      · simp only [Marking.set] at hc'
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
      · obtain ⟨h₁, h₂⟩ := hsuppL c j e' d' he' hc'
        exact ⟨List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂⟩
      · refine (markedEdges_set_perm hT ha ha₀ he hc (some d)).trans ?_
        rw [hE, Option.toList_some]
        exact ((hperm.append_right _).trans (List.perm_append_singleton _ _))
      · simp [hmap]
      · intro E hE'
        rcases List.mem_cons.mp hE' with rfl | hE'
        · exact Or.inl ⟨a, i, d, ha, ha₀, e, he, hE⟩
        · exact hplaced E hE'
    · have hends := ends_of_pick_local hE
      have hi : i < (m.locals a).length := by
        rw [hlenL a]
        exact (List.getElem?_eq_some_iff.mp he).1
      have hc : (m.locals a)[i]? = some none := by
        rcases hm : (m.locals a)[i]? with _ | c
        · exact absurd hm (by rw [List.getElem?_eq_none_iff]; omega)
        · rcases c with _ | d'
          · rfl
          · obtain ⟨h₁, h₂⟩ := hsuppL a i e d' he hm
            exact absurd (by rcases hends with ⟨h₃, -⟩ | ⟨h₃, -⟩ <;> rwa [h₃]) hp.2
      refine ⟨m.setLocal a i (some d), (u, v, k) :: l, hlen, fun c => ?_,
        fun c j e' d' he' hc' => ?_, fun c j e' d' he' hc' => ?_, ?_, ?_, ?_⟩
      · simp only [Marking.setLocal]
        split
        · rw [List.length_set]
          exact hlenL c
        · exact hlenL c
      · obtain ⟨h₀, h₁, h₂⟩ := hsupp c j e' d' he' hc'
        exact ⟨h₀, List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂⟩
      · simp only [Marking.setLocal] at hc'
        split at hc'
        · rename_i hca
          subst hca
          by_cases hij : j = i
          · subst hij
            rw [List.getElem?_set_self hi, Option.some.injEq, Option.some.injEq] at hc'
            subst hc'
            rw [he, Option.some.injEq] at he'
            subst he'
            refine ⟨?_, ?_⟩ <;> rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
              first | (rw [← h₁]; exact hus) | (rw [← h₂]; exact hvs)
          · rw [List.getElem?_set_ne (Ne.symm hij)] at hc'
            obtain ⟨h₁, h₂⟩ := hsuppL c j e' d' he' hc'
            exact ⟨List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂⟩
        · obtain ⟨h₁, h₂⟩ := hsuppL c j e' d' he' hc'
          exact ⟨List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂⟩
      · refine (markedEdges_setLocal_perm hT ha he hc (some d)).trans ?_
        rw [hE, Option.toList_some]
        exact ((hperm.append_right _).trans (List.perm_append_singleton _ _))
      · simp [hmap]
      · intro E hE'
        rcases List.mem_cons.mp hE' with rfl | hE'
        · exact Or.inr ⟨a, i, d, ha, e, he, hE⟩
        · exact hplaced E hE'

/-- **A path is a valid marking from its start to its end**: in a well-formed tree, for a path in
any graph on the local vertices, each of whose steps is a placed edge taken in its direction, some
marking is valid, has its start as its only source and its end as its only sink, has records of
one choice for each link edge, and has as its chosen edges, up to order, placed edges `l`, one for
each step of the path. -/
theorem exists_walkMarking_valid (hT : T.WellFormed) {G : SimpleGraph (List α × V)}
    {y₀ y₁ : List α × V} (p : G.Walk y₀ y₁) (hp : p.IsPath)
    (hdir : ∀ dd ∈ p.darts, ∃ k, T.PlacedEdge K (dd.fst, dd.snd, k)) :
    ∃ (m : Marking α) (l : List ((List α × V) × (List α × V) × Int)),
      T.MarkingValid K m ∧ (∀ s, T.surplusCount K m s T.addresses.toFinset ≤ 1) ∧
      (∀ a, (m.record a).length = (T.pairEdges K a).length) ∧ T.markedGain K m = gainOf l ∧
      l.map (fun E => (E.1, E.2.1)) = p.darts.map (fun dd => dd.toProd) ∧
      ∀ E ∈ l, T.PlacedEdge K E := by
  obtain ⟨m, l, hlen, -, hsupp, -, hperm, hmap, hplaced⟩ := exists_walkMarking hT.nodup p hp hdir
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
  refine ⟨m, l, ⟨fun a _ _ => hlen a, fun a _ _ q hq => ?_, fun a _ v _ s => ?_⟩, fun s => ?_,
    hlen, ?_, hmap, hplaced⟩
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
  · unfold markedGain gainOf
    exact (hperm.map _).sum_eq

/-! ## Gains of addresses -/

omit [DecidableEq α] [DecidableEq V] in
/-- **An address gains at most the largest gains of its edges**: the sum, over the local edges of
its index and the link edges of its link, of their largest gains in absolute value. -/
theorem natAbs_ownGain_le (a : List α) :
    (T.ownGain K m a).natAbs ≤
      ((K.localEdges (T.label a)).map edgeBound).sum + ((T.pairEdges K a).map edgeBound).sum := by
  have h₁ : (gainOf (T.localsAt K m a)).natAbs ≤ ((K.localEdges (T.label a)).map edgeBound).sum :=
    natAbs_gainOf_chosenEdges_le edgeBound fun e _ d F h => natAbs_le_edgeBound h
  have h₂ : (gainOf (T.recordAt K m a)).natAbs ≤ ((T.pairEdges K a).map edgeBound).sum :=
    natAbs_gainOf_chosenEdges_le edgeBound fun e _ d F h => natAbs_le_edgeBound h
  unfold ownGain
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add h₁ ?_)
  split
  · exact Nat.zero_le _
  · exact h₂

omit [DecidableEq α] [DecidableEq V] in
/-- **A marked tree gains at most its number of addresses times a bound on the gains of its
addresses.** -/
theorem natAbs_markedGain_le_of_own (hT : T.addresses.Nodup) {η : Nat}
    (h : ∀ a ∈ T.addresses, (T.ownGain K m a).natAbs ≤ η) :
    (T.markedGain K m).natAbs ≤ T.addresses.length * η := by
  classical
  rw [markedGain_eq hT]
  calc (∑ a ∈ T.addresses.toFinset, T.ownGain K m a).natAbs
      ≤ ∑ a ∈ T.addresses.toFinset, (T.ownGain K m a).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _a ∈ T.addresses.toFinset, η :=
        Finset.sum_le_sum fun a ha => h a (List.mem_toFinset.mp ha)
    _ = T.addresses.toFinset.card * η := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ T.addresses.length * η := Nat.mul_le_mul_right _ (List.toFinset_card_le _)

end AddressTree

end Matchings
end Contraction
