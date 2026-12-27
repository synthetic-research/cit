import TranscendentalSyntaxMathlib.Width.CycleRankOne
import TranscendentalSyntaxMathlib.Width.MarkedGrafts

/-!
# Marked contexts

Lemma 7.10 "Marked contexts" (RES-080) of Paper IV (Resources), Section 7.5 ("Marked contexts"),
all four parts, on the marked address trees of `Width/MarkedTrees.lean`, for a repeat `g`,
`x' :: (c₀ ++ g)` (the paper's `γ` above `γ'`, with `γ₀ = c₀ ++ g`), its closing `Γ°`
(`Width/MarkedClosings.lean`) and its graft `Γ'` (`Width/MarkedGrafts.lean`).

* **The marking of the graft** (`pairEdges_graft`, `recordAt_graft`, `sum_children_graft`,
  `degree_graft`, `surplusCount_graft`, `surplusCount_graft_addresses`, `profile_graft`,
  `MarkingValid.graft`): each address of the graft has the local edges, the record and the
  children of the address behind it, so each local vertex meets the chosen edges it meets in the
  tree, in number and direction; the subtree at an address loses only addresses of the closing,
  which has no sources or sinks, so its numbers of sources and of sinks, and the profile of the
  address, are those of the address behind it.
* **Gains** (`markedGain_graft`, `markedGain_split`): the gain of the graft is the sum of the gains
  of the addresses of the tree outside the closing, and the gain of the tree is that of the
  closing plus that of the graft, each link counted with the address below it.
* **The lemma** (`markedContexts_one`, `markedContexts_two`, `markedContexts_three`,
  `markedContexts_four`): (1) the closing is a connected matching of cycle rank `1` and the graft
  a tree matching with fewer addresses; (2) at each local vertex of the closing as many chosen
  edges enter as leave, and the gain of the tree is that of the closing plus that of the graft;
  (3) each local vertex of the graft has the chosen edges of the vertex behind it, the marking of
  the graft is valid, with the numbers of sources and of sinks of the tree, so at most one of
  each; (4) if the profiles of the tree lie in a set of at most `n` profiles, and every closing of
  a repeat, of the tree and of every tree obtained from it by cuts (`Cut`), has gain `0`, then a
  tree obtained by cuts has the gain of the tree, and is a tree matching, well formed with links
  between partners, with a valid marking, at most one source and at most one sink, no repeat, and
  at most `1 + δ + ⋯ + δ^n` addresses.
* **Counting** (`length_le_of_noRepeat`, `card_length_le`, `length_addresses_le`): without
  repeats, the non-empty ends of an address have distinct profiles, so an address has at most `n`
  steps; each address has at most `δ` children, at distinct positions on `R`, so there are at most
  `δ^ℓ` addresses of length `ℓ`.

The readings of the statement:

* `Γ` is a rooted tree matching given as a well-formed address tree whose links join partners.
  That every rooted tree matching is so given stays by hand: root the tree, and give each other
  instance, as its step, the position at which its link meets its parent. The converse, that such
  a tree is a tree matching with a root, is `WellFormed.isTreeMatching`.
* `Γ` is marked by a valid `Marking` of a `MarkingScheme`. Its records hold one choice for each
  link edge, in an allowed direction when it chooses one (`MarkingValid.record_length`,
  `MarkingValid.record_allowed`): this states the paper's condition that each chosen edge has an
  allowed direction, every marking of the paper is so encoded, and two valid records are equal
  exactly when they choose the same link edges in the same directions, as the paper's profiles
  compare them.
* The instances of `Γ°` are the addresses of the subtree of `γ` outside that of `γ'`
  (`closingAddresses`), read in the tree, with their chosen edges and the new link carrying the
  record of `γ` (`closingEdges`); its matching is the closing of `Width/TreeParts.lean`.
* Part (4): that `n` bounds the number of profiles is read on the profiles of the instances of
  `Γ` other than the root, which lie in a set `Q` of at most `n` profiles; a bound on all profiles
  gives this. The profiles of a graft are profiles of the tree (`profile_graft`), so `Q` serves
  along the cuts. The tree matching of the conclusion is one obtained from `Γ` by cuts.
* Parts (1) and (2), and (3) but for its last clause, do not use the bound on sources and sinks.

Uses, from the core: `Clause`. From this package: `Width/AddressTrees.lean` (`AddressTree` with
`addresses`, `down`, `label`, `Partners`, `toInteraction`, `WellFormed`,
`WellFormed.isTreeMatching`, `WellFormed.nodup`, `WellFormed.root_mem`, `WellFormed.siblings` and
`WellFormed.tail`), `Width/CycleRankOne.lean` (`AddressTree.Partners.positionOn_down`,
`card_positionsOnR_le`, `maxPositionsOnR` and `mem_positionsOnR`), `Width/MarkedClosings.lean`
(`AddressTree.closing_balanced`, `AddressTree.closingAddresses`, `AddressTree.closingEdges`,
`AddressTree.gainOf_closingEdges`, `AddressTree.mem_closingAddresses` and
`AddressTree.surplusCount_closing`), `Width/MarkedGrafts.lean` (`AddressTree.graft`,
`AddressTree.graft_cases`, `AddressTree.graft_cons`, `AddressTree.graftPre_injOn`,
`AddressTree.graftPre_mem`, `AddressTree.graftPre_ne_nil`, `AddressTree.graftPre_nil`,
`AddressTree.image_graftPre_subtreeAt`, `AddressTree.label_graftPre_tail`,
`AddressTree.length_graft_lt`, `AddressTree.mem_graft`, `AddressTree.Partners.graft`,
`AddressTree.WellFormed.graft`, `graftPre` and `Marking.graft`), `Width/MarkedTrees.lean`
(`AddressTree.degree`, `AddressTree.degree_eq`, `AddressTree.IsRepeat`, `AddressTree.IsRepeat.key`,
`AddressTree.localsAt`, `AddressTree.markedGain`, `AddressTree.markedGain_eq`,
`AddressTree.MarkingValid`, `AddressTree.MarkingValid.degree_le`,
`AddressTree.MarkingValid.record_allowed`, `AddressTree.MarkingValid.record_length`,
`AddressTree.mem_subtreeAt`, `AddressTree.ownGain`, `AddressTree.pairEdges`, `AddressTree.profile`,
`AddressTree.recordAt`, `AddressTree.subtreeAt`, `AddressTree.subtreeAt_nil`,
`AddressTree.surplusAt`, `AddressTree.surplusCount`, `chosenEdges`, `countAt`, `gainOf`, `Marking`,
`Marking.record`; `MarkingScheme` with `linkEdges` and `vertices`), `Width/Matchings.lean`
(`Connected`, `cycleRank`, `IsMatching` and `IsTreeMatching`) and `Width/TreeParts.lean`
(`AddressTree.closing`, `AddressTree.connected_closing`, `AddressTree.cycleRank_closing`,
`AddressTree.isMatching_closing` and `AddressTree.WellFormed.suffix_mem`). From Mathlib: `add_comm`,
`Eq.trans_le`, `Fintype`, `le_trans`, `List.mem_toFinset`, `List.toFinset`,
`List.toFinset_card_of_nodup`, `LT.lt.le`, `Nat.strong_induction_on`, `pow_succ'`, `pow_zero`,
`Relation.ReflTransGen`, `Relation.ReflTransGen.head`, `Relation.ReflTransGen.refl`,
`Relation.ReflTransGen.tail`, `zero_add`; `Finset` with `card`, `card_eq_sum_card_fiberwise`,
`card_le_card_of_injOn`, `card_le_mul_card_image_of_maps_to`, `card_le_one`, `card_range`, `filter`,
`filter_congr`, `image`, `mem_coe`, `mem_filter`, `mem_range`, `mem_sdiff`, `range`, `sdiff_subset`,
`sum_congr`, `sum_eq_zero_iff`, `sum_image`, `sum_le_sum`, `sum_nbij'`, `sum_sdiff` and
`sum_subset`; `Set` with `InjOn` and `MapsTo`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v w x

namespace AddressTree

variable {ι : Type u} {Symbol : Type v} {α : Type w} {V : Type x} [DecidableEq α]
  [DecidableEq V] {K : MarkingScheme ι V} {T : AddressTree ι α} {m : Marking α}
  {g c₀ : List α} {x' : α}

/-! ## The marking of the graft -/

omit [DecidableEq V] in
/-- The local edges of an address of the graft are those of the address behind it. -/
theorem localsAt_graft (a : List α) :
    (T.graft g (x' :: (c₀ ++ g))).localsAt K (m.graft g (x' :: (c₀ ++ g))) a =
      T.localsAt K m (graftPre g (x' :: (c₀ ++ g)) a) :=
  rfl

/-- The link edges of an address of the graft other than the root are those of the address
behind it. -/
theorem pairEdges_graft (h : T.IsRepeat K m g c₀ x') {a : List α}
    (ha : a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses) (ha₀ : a ≠ []) :
    (T.graft g (x' :: (c₀ ++ g))).pairEdges K a =
      T.pairEdges K (graftPre g (x' :: (c₀ ++ g)) a) := by
  change K.linkEdges (T.label (graftPre g _ a.tail)) _ _ _ = _
  rw [label_graftPre_tail h ha ha₀]
  rfl

/-- The record of an address of the graft other than the root is that of the address behind it. -/
theorem recordAt_graft (h : T.IsRepeat K m g c₀ x') {a : List α}
    (ha : a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses) (ha₀ : a ≠ []) :
    (T.graft g (x' :: (c₀ ++ g))).recordAt K (m.graft g (x' :: (c₀ ++ g))) a =
      T.recordAt K m (graftPre g (x' :: (c₀ ++ g)) a) := by
  change chosenEdges _ (m.record (graftPre g _ a)) = _
  rw [pairEdges_graft h ha ha₀]
  rfl

/-- The record behind a child `y :: t` of the graft is that of the child `y :: graftPre t` of the
tree. -/
theorem recordAt_graftPre_cons (h : T.IsRepeat K m g c₀ x') {y : α} {t : List α}
    (hw : y :: t ∈ (T.graft g (x' :: (c₀ ++ g))).addresses) :
    T.recordAt K m (graftPre g (x' :: (c₀ ++ g)) (y :: t)) =
      T.recordAt K m (y :: graftPre g (x' :: (c₀ ++ g)) t) := by
  obtain ⟨-, h₂, h₃, h₄, h₅⟩ := graft_cons h hw
  have h₁ := label_graftPre_tail h hw (List.cons_ne_nil y t)
  simp only [List.tail_cons] at h₁
  simp only [recordAt, pairEdges, List.tail_cons, ← h₁, h₂, h₃, h₄, h₅]

/-- A child of an address of the graft lies at each child of the address behind it. -/
theorem cons_mem_graft (h : T.IsRepeat K m g c₀ x') {a : List α} {y : α}
    (ha : a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses)
    (hy : y :: graftPre g (x' :: (c₀ ++ g)) a ∈ T.addresses) :
    y :: a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses := by
  rcases graft_cases ha with ⟨-, hga, ea⟩ | ⟨s, -, rfl, ea⟩
  · rw [ea] at hy
    by_cases hgy : g <:+ y :: a
    · rcases List.suffix_cons_iff.mp hgy with e | e
      · rw [← e]
        exact mem_graft.mpr (Or.inr ⟨[], h.2.2.1, rfl⟩)
      · exact (hga e).elim
    · exact mem_graft.mpr (Or.inl ⟨hy, hgy⟩)
  · rw [ea] at hy
    exact mem_graft.mpr (Or.inr ⟨y :: s, hy, rfl⟩)

/-- **The children of an address of the graft** carry, on the side of their parent, the records
of the children of the address behind it. -/
theorem sum_children_graft (h : T.IsRepeat K m g c₀ x') {a : List α}
    (ha : a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses) (s : Bool) (v : V) :
    ∑ b ∈ (T.graft g (x' :: (c₀ ++ g))).addresses.toFinset with b ≠ [] ∧ b.tail = a,
        countAt s ((T.graft g (x' :: (c₀ ++ g))).recordAt K (m.graft g (x' :: (c₀ ++ g))) b)
          (false, v) =
      ∑ b ∈ T.addresses.toFinset with b ≠ [] ∧ b.tail = graftPre g (x' :: (c₀ ++ g)) a,
        countAt s (T.recordAt K m b) (false, v) := by
  refine Finset.sum_nbij' (fun b => b.take 1 ++ graftPre g (x' :: (c₀ ++ g)) a)
    (fun b => b.take 1 ++ a) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, List.mem_toFinset] at hb ⊢
    obtain ⟨hb, hb₀, hbt⟩ := hb
    obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hb₀
    simp only [List.tail_cons] at hbt
    subst hbt
    exact ⟨(graft_cons h hb).1, List.cons_ne_nil _ _, rfl⟩
  · intro b hb
    simp only [Finset.mem_filter, List.mem_toFinset] at hb ⊢
    obtain ⟨hb, hb₀, hbt⟩ := hb
    obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hb₀
    simp only [List.tail_cons] at hbt
    subst hbt
    exact ⟨cons_mem_graft h ha hb, List.cons_ne_nil _ _, rfl⟩
  · intro b hb
    simp only [Finset.mem_filter, List.mem_toFinset] at hb
    obtain ⟨-, hb₀, hbt⟩ := hb
    obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hb₀
    simp only [List.tail_cons] at hbt
    subst hbt
    rfl
  · intro b hb
    simp only [Finset.mem_filter, List.mem_toFinset] at hb
    obtain ⟨-, hb₀, hbt⟩ := hb
    obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hb₀
    simp only [List.tail_cons] at hbt
    subst hbt
    rfl
  · intro b hb
    simp only [Finset.mem_filter, List.mem_toFinset] at hb
    obtain ⟨hb, hb₀, hbt⟩ := hb
    obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hb₀
    simp only [List.tail_cons] at hbt
    subst hbt
    simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    rw [recordAt_graft h hb (List.cons_ne_nil y t), recordAt_graftPre_cons h hb]

/-- **Part (3) of the lemma, degrees**: each local vertex of the graft meets the chosen edges of
the local vertex behind it, in number and direction. -/
theorem degree_graft (hT : T.WellFormed) (h : T.IsRepeat K m g c₀ x') {a : List α}
    (ha : a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses) (s : Bool) (v : V) :
    (T.graft g (x' :: (c₀ ++ g))).degree K (m.graft g (x' :: (c₀ ++ g))) s a v =
      T.degree K m s (graftPre g (x' :: (c₀ ++ g)) a) v := by
  rw [degree_eq (hT.graft h).nodup, degree_eq hT.nodup, sum_children_graft h ha s v,
    localsAt_graft]
  have hpa := graftPre_mem ha
  by_cases ha₀ : a = []
  · subst ha₀
    rw [graftPre_nil h.2.1]
    simp only [ha, hT.root_mem, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
  · simp only [ha, hpa, ne_eq, ha₀, graftPre_ne_nil ha ha₀, not_false_eq_true, and_self,
      ↓reduceIte, recordAt_graft h ha ha₀]

/-- The sources and the sinks of an address of the graft are those of the address behind it. -/
theorem surplusAt_graft (hT : T.WellFormed) (h : T.IsRepeat K m g c₀ x') {a : List α}
    (ha : a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses) (s : Bool) :
    (T.graft g (x' :: (c₀ ++ g))).surplusAt K (m.graft g (x' :: (c₀ ++ g))) s a =
      T.surplusAt K m s (graftPre g (x' :: (c₀ ++ g)) a) := by
  unfold surplusAt
  refine Finset.filter_congr fun v _ => ?_
  rw [degree_graft hT h ha, degree_graft hT h ha]

/-- **The subtree of the graft at an address has the numbers of sources and of sinks of the
subtree of the tree at the address behind it**: it misses only addresses of the closing. -/
theorem surplusCount_graft (hT : T.WellFormed) (h : T.IsRepeat K m g c₀ x') {a : List α}
    (ha : a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses) (s : Bool) :
    (T.graft g (x' :: (c₀ ++ g))).surplusCount K (m.graft g (x' :: (c₀ ++ g))) s
        ((T.graft g (x' :: (c₀ ++ g))).subtreeAt a) =
      T.surplusCount K m s (T.subtreeAt (graftPre g (x' :: (c₀ ++ g)) a)) := by
  have hinj : Set.InjOn (graftPre g (x' :: (c₀ ++ g)))
      ((T.graft g (x' :: (c₀ ++ g))).subtreeAt a : Set (List α)) := fun b hb b' hb' e =>
    graftPre_injOn (mem_subtreeAt.mp hb).1 (mem_subtreeAt.mp hb').1 e
  have h0 := surplusCount_closing h s
  unfold surplusCount at h0 ⊢
  calc ∑ b ∈ (T.graft g (x' :: (c₀ ++ g))).subtreeAt a,
        ((T.graft g (x' :: (c₀ ++ g))).surplusAt K (m.graft g (x' :: (c₀ ++ g))) s b).card
      = ∑ b ∈ (T.graft g (x' :: (c₀ ++ g))).subtreeAt a,
          (T.surplusAt K m s (graftPre g (x' :: (c₀ ++ g)) b)).card :=
        Finset.sum_congr rfl fun b hb => by rw [surplusAt_graft hT h (mem_subtreeAt.mp hb).1 s]
    _ = ∑ b ∈ ((T.graft g (x' :: (c₀ ++ g))).subtreeAt a).image (graftPre g (x' :: (c₀ ++ g))),
          (T.surplusAt K m s b).card :=
        (Finset.sum_image (f := fun b => (T.surplusAt K m s b).card) hinj).symm
    _ = ∑ b ∈ T.subtreeAt (graftPre g (x' :: (c₀ ++ g)) a) \
          (T.closingAddresses g c₀ x').toFinset, (T.surplusAt K m s b).card := by
        rw [image_graftPre_subtreeAt ha]
    _ = ∑ b ∈ T.subtreeAt (graftPre g (x' :: (c₀ ++ g)) a), (T.surplusAt K m s b).card := by
        refine Finset.sum_subset Finset.sdiff_subset fun b hb hb' => ?_
        have hbc : b ∈ (T.closingAddresses g c₀ x').toFinset := by
          by_contra hbc
          exact hb' (Finset.mem_sdiff.mpr ⟨hb, hbc⟩)
        exact (Finset.sum_eq_zero_iff.mp h0) b hbc

/-- **The profile of an address of the graft** other than the root is that of the address behind
it. -/
theorem profile_graft (hT : T.WellFormed) (h : T.IsRepeat K m g c₀ x') {a : List α}
    (ha : a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses) (ha₀ : a ≠ []) :
    (T.graft g (x' :: (c₀ ++ g))).profile K (m.graft g (x' :: (c₀ ++ g))) a =
      T.profile K m (graftPre g (x' :: (c₀ ++ g)) a) := by
  unfold profile
  rw [surplusCount_graft hT h ha, surplusCount_graft hT h ha]
  change ((T.label (graftPre g _ a.tail), _, _, _), _, _, _) = _
  rw [label_graftPre_tail h ha ha₀]
  rfl

/-- **Part (3) of the lemma, the marking of the graft is valid**: its records have one choice for
each link edge, in an allowed direction, and its local vertices meet the chosen edges of the
vertices behind them. -/
theorem MarkingValid.graft (hT : T.WellFormed) (hm : T.MarkingValid K m)
    (h : T.IsRepeat K m g c₀ x') :
    (T.graft g (x' :: (c₀ ++ g))).MarkingValid K (m.graft g (x' :: (c₀ ++ g))) where
  record_length a ha ha₀ := by
    change (m.record (graftPre g _ a)).length = _
    rw [pairEdges_graft h ha ha₀]
    exact hm.record_length _ (graftPre_mem ha) (graftPre_ne_nil ha ha₀)
  record_allowed a ha ha₀ := by
    rw [pairEdges_graft h ha ha₀]
    exact hm.record_allowed _ (graftPre_mem ha) (graftPre_ne_nil ha ha₀)
  degree_le a ha v hv s := by
    rw [degree_graft hT h ha]
    exact hm.degree_le _ (graftPre_mem ha) v hv s

/-- The addresses behind the addresses of the graft are those of the tree outside the closing. -/
theorem image_graftPre (hT : T.WellFormed) (h : T.IsRepeat K m g c₀ x') :
    (T.graft g (x' :: (c₀ ++ g))).addresses.toFinset.image (graftPre g (x' :: (c₀ ++ g))) =
      T.addresses.toFinset \ (T.closingAddresses g c₀ x').toFinset := by
  have := image_graftPre_subtreeAt (hT.graft h).root_mem
  rwa [subtreeAt_nil, graftPre_nil h.2.1, subtreeAt_nil] at this

/-- **The gain of the graft** is the sum of the gains of the addresses of the tree outside the
closing. -/
theorem markedGain_graft (hT : T.WellFormed) (h : T.IsRepeat K m g c₀ x') :
    (T.graft g (x' :: (c₀ ++ g))).markedGain K (m.graft g (x' :: (c₀ ++ g))) =
      ∑ b ∈ T.addresses.toFinset \ (T.closingAddresses g c₀ x').toFinset, T.ownGain K m b := by
  have hinj : Set.InjOn (graftPre g (x' :: (c₀ ++ g)))
      ((T.graft g (x' :: (c₀ ++ g))).addresses.toFinset : Set (List α)) := fun b hb b' hb' e =>
    graftPre_injOn (List.mem_toFinset.mp hb) (List.mem_toFinset.mp hb') e
  rw [markedGain_eq (hT.graft h).nodup, ← image_graftPre hT h, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := List.mem_toFinset.mp ha
  by_cases ha₀ : a = []
  · subst ha₀
    unfold ownGain
    rw [localsAt_graft, graftPre_nil h.2.1]
    simp
  · unfold ownGain
    rw [localsAt_graft, recordAt_graft h ha' ha₀]
    simp [ha₀, graftPre_ne_nil ha' ha₀]

/-- **The gain of the tree is that of the closing plus that of the graft.** -/
theorem markedGain_split (hT : T.WellFormed) (h : T.IsRepeat K m g c₀ x') :
    T.markedGain K m = gainOf (T.closingEdges K m g c₀ x') +
      (T.graft g (x' :: (c₀ ++ g))).markedGain K (m.graft g (x' :: (c₀ ++ g))) := by
  have hsub : (T.closingAddresses g c₀ x').toFinset ⊆ T.addresses.toFinset := fun a ha =>
    List.mem_toFinset.mpr (mem_closingAddresses.mp (List.mem_toFinset.mp ha)).1
  rw [markedGain_graft hT h, gainOf_closingEdges hT.nodup h.2.1, markedGain_eq hT.nodup, add_comm,
    Finset.sum_sdiff hsub]

/-! ## The lemma -/

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

/-- **Lemma "Marked contexts" (1)** (Paper IV, Lemma 7.10): for a repeat of a well-formed tree
whose links join partners, the closing is a connected matching of cycle rank `1`, and the graft is
a tree matching with fewer addresses. -/
theorem markedContexts_one (hT : T.WellFormed) (hp : T.Partners P R)
    (h : T.IsRepeat K m g c₀ x') :
    (IsMatching P R (T.closing g c₀ x') ∧ Connected (T.closing g c₀ x') ∧
      cycleRank (T.closing g c₀ x') = 1) ∧
    IsTreeMatching P R (T.graft g (x' :: (c₀ ++ g))).toInteraction ∧
      (T.graft g (x' :: (c₀ ++ g))).addresses.length < T.addresses.length := by
  obtain ⟨-, -, k₃, k₄, -⟩ := h.key
  exact ⟨⟨isMatching_closing hT hp h.1 h.2.1 h.2.2.1 ⟨k₃, k₄⟩, connected_closing hT g c₀ x',
    cycleRank_closing hT g c₀ x'⟩, (hT.graft h).isTreeMatching (hp.graft h),
    length_graft_lt hT h⟩

/-- **Lemma "Marked contexts" (2)**: for a valid marking, at each local vertex of the closing as
many chosen edges enter as leave, and the gain of the tree is the sum of the gains of the closing
and of the graft. -/
theorem markedContexts_two (hT : T.WellFormed) (hm : T.MarkingValid K m)
    (h : T.IsRepeat K m g c₀ x') :
    (∀ c ∈ T.closingAddresses g c₀ x', ∀ v ∈ K.vertices (T.label c),
      countAt false (T.closingEdges K m g c₀ x') (c, v) =
        countAt true (T.closingEdges K m g c₀ x') (c, v)) ∧
    T.markedGain K m = gainOf (T.closingEdges K m g c₀ x') +
      (T.graft g (x' :: (c₀ ++ g))).markedGain K (m.graft g (x' :: (c₀ ++ g))) :=
  ⟨fun _ hc _ hv => closing_balanced hT hm h hc hv, markedGain_split hT h⟩

/-- The graft has the numbers of sources and of sinks of the tree. -/
theorem surplusCount_graft_addresses (hT : T.WellFormed) (h : T.IsRepeat K m g c₀ x') (s : Bool) :
    (T.graft g (x' :: (c₀ ++ g))).surplusCount K (m.graft g (x' :: (c₀ ++ g))) s
        (T.graft g (x' :: (c₀ ++ g))).addresses.toFinset =
      T.surplusCount K m s T.addresses.toFinset := by
  have := surplusCount_graft hT h (hT.graft h).root_mem s
  rwa [subtreeAt_nil, graftPre_nil h.2.1, subtreeAt_nil] at this

/-- **Lemma "Marked contexts" (3)**: each local vertex of the graft has the chosen edges of the
local vertex of the tree behind it, in number and direction; so the marking of the graft is
valid, with the numbers of sources and of sinks of the tree, and at most one source and at most
one sink when the tree has. -/
theorem markedContexts_three (hT : T.WellFormed) (hm : T.MarkingValid K m)
    (hs : ∀ s, T.surplusCount K m s T.addresses.toFinset ≤ 1) (h : T.IsRepeat K m g c₀ x') :
    (∀ a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses, ∀ s v,
      (T.graft g (x' :: (c₀ ++ g))).degree K (m.graft g (x' :: (c₀ ++ g))) s a v =
        T.degree K m s (graftPre g (x' :: (c₀ ++ g)) a) v) ∧
    (T.graft g (x' :: (c₀ ++ g))).MarkingValid K (m.graft g (x' :: (c₀ ++ g))) ∧
    (∀ s, (T.graft g (x' :: (c₀ ++ g))).surplusCount K (m.graft g (x' :: (c₀ ++ g))) s
        (T.graft g (x' :: (c₀ ++ g))).addresses.toFinset =
      T.surplusCount K m s T.addresses.toFinset) ∧
    ∀ s, (T.graft g (x' :: (c₀ ++ g))).surplusCount K (m.graft g (x' :: (c₀ ++ g))) s
        (T.graft g (x' :: (c₀ ++ g))).addresses.toFinset ≤ 1 :=
  ⟨fun _ ha s v => degree_graft hT h ha s v, hm.graft hT h, surplusCount_graft_addresses hT h,
    fun s => (surplusCount_graft_addresses hT h s).trans_le (hs s)⟩

/-- **A cut**: a marked tree and the graft of one of its repeats, with its marking; the paper's
replacement of `Γ` by `Γ'`. -/
def Cut (K : MarkingScheme ι V) (p q : AddressTree ι α × Marking α) : Prop :=
  ∃ g c₀ x', p.1.IsRepeat K p.2 g c₀ x' ∧
    q = (p.1.graft g (x' :: (c₀ ++ g)), p.2.graft g (x' :: (c₀ ++ g)))

/-- **Without repeats an address has at most `n` steps**, when the profiles lie in a set of at
most `n`: the non-empty ends of the address, the instances of its branch other than the root, have
distinct profiles. -/
theorem length_le_of_noRepeat (hT : T.WellFormed) (hnr : ∀ g c₀ x', ¬ T.IsRepeat K m g c₀ x')
    {Q : Finset ((ι × Nat × ι × Nat) × List (Option Bool) × Nat × Nat)} {n : Nat}
    (hQ : Q.card ≤ n) (hprof : ∀ a ∈ T.addresses, a ≠ [] → T.profile K m a ∈ Q) {a : List α}
    (ha : a ∈ T.addresses) : a.length ≤ n := by
  have key : ∀ i j, i < j → j < a.length →
      T.profile K m (a.drop i) ≠ T.profile K m (a.drop j) := by
    intro i j hij hj e
    have hsplit : a.drop i = (a.drop i).take (j - i) ++ a.drop j := by
      conv_lhs => rw [← List.take_append_drop (j - i) (a.drop i)]
      rw [List.drop_drop, Nat.add_sub_of_le hij.le]
    have hne : (a.drop i).take (j - i) ≠ [] := by
      intro e'
      have := congrArg List.length e'
      simp only [List.length_take, List.length_drop, List.length_nil] at this
      omega
    obtain ⟨y, c, hyc⟩ := List.exists_cons_of_ne_nil hne
    rw [hyc, List.cons_append] at hsplit
    refine hnr (a.drop j) c y ⟨hT.suffix_mem ha (List.drop_suffix j a), fun e' => ?_, ?_, ?_⟩
    · have := congrArg List.length e'
      simp only [List.length_drop, List.length_nil] at this
      omega
    · rw [← hsplit]
      exact hT.suffix_mem ha (List.drop_suffix i a)
    · rw [← hsplit]
      exact e.symm
  have hmaps : Set.MapsTo (fun i => T.profile K m (a.drop i)) (Finset.range a.length : Set Nat)
      (Q : Set ((ι × Nat × ι × Nat) × List (Option Bool) × Nat × Nat)) := by
    intro i hi
    have hi' : i < a.length := Finset.mem_range.mp hi
    refine hprof _ (hT.suffix_mem ha (List.drop_suffix i a)) fun e' => ?_
    have := congrArg List.length e'
    simp only [List.length_drop, List.length_nil] at this
    omega
  have hinj : Set.InjOn (fun i => T.profile K m (a.drop i)) (Finset.range a.length : Set Nat) := by
    intro i hi j hj e
    have hi' : i < a.length := Finset.mem_range.mp hi
    have hj' : j < a.length := Finset.mem_range.mp hj
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · exact (key i j hij hj' e).elim
    · exact hij
    · exact (key j i hij hi' e.symm).elim
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  simp only [Finset.card_range] at this
  omega

omit [DecidableEq V] in
/-- **At most `δ^ℓ` addresses of length `ℓ`**: each address has at most `δ` children, linked at
distinct positions on `R` of its index. -/
theorem card_length_le [Fintype ι] (hT : T.WellFormed) (hp : T.Partners P R) (ℓ : Nat) :
    (T.addresses.toFinset.filter fun a => a.length = ℓ).card ≤ maxPositionsOnR P R ^ ℓ := by
  induction ℓ with
  | zero =>
    rw [pow_zero]
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, List.length_eq_zero_iff] at ha hb
    rw [ha.2, hb.2]
  | succ ℓ ih =>
    have hmaps : ∀ a ∈ T.addresses.toFinset.filter (fun a => a.length = ℓ + 1),
        a.tail ∈ T.addresses.toFinset.filter (fun a => a.length = ℓ) := by
      intro a ha
      simp only [Finset.mem_filter, List.mem_toFinset] at ha ⊢
      obtain ⟨ha, hl⟩ := ha
      have ha0 : a ≠ [] := fun e => by simp [e] at hl
      obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil ha0
      simp only [List.length_cons, List.tail_cons] at hl ⊢
      exact ⟨hT.tail ha, by omega⟩
    have hfib : ∀ b ∈ T.addresses.toFinset.filter (fun a => a.length = ℓ),
        ((T.addresses.toFinset.filter fun a => a.length = ℓ + 1).filter
          fun a => a.tail = b).card ≤ maxPositionsOnR P R := by
      intro b _
      refine le_trans (Finset.card_le_card_of_injOn T.down ?_ ?_) (card_positionsOnR_le (T.label b))
      · intro a ha
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, List.mem_toFinset] at ha
        obtain ⟨⟨haT, hl⟩, hab⟩ := ha
        have ha0 : a ≠ [] := fun e => by simp [e] at hl
        obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil ha0
        simp only [List.tail_cons] at hab
        subst hab
        exact Finset.mem_coe.mpr (mem_positionsOnR.mpr (hp.positionOn_down haT))
      · intro a ha a' ha' e
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, List.mem_toFinset] at ha ha'
        obtain ⟨⟨haT, hl⟩, hab⟩ := ha
        obtain ⟨⟨haT', hl'⟩, hab'⟩ := ha'
        have ha0 : a ≠ [] := fun e => by simp [e] at hl
        have ha0' : a' ≠ [] := fun e => by simp [e] at hl'
        obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil ha0
        obtain ⟨y', t', rfl⟩ := List.exists_cons_of_ne_nil ha0'
        simp only [List.tail_cons] at hab hab'
        subst hab hab'
        rw [hT.siblings haT haT' e]
    calc _ ≤ maxPositionsOnR P R * (T.addresses.toFinset.filter fun a => a.length = ℓ).card :=
          Finset.card_le_mul_card_image_of_maps_to hmaps _ hfib
      _ ≤ maxPositionsOnR P R * maxPositionsOnR P R ^ ℓ := Nat.mul_le_mul_left _ ih
      _ = maxPositionsOnR P R ^ (ℓ + 1) := (pow_succ' _ _).symm

omit [DecidableEq V] [DecidableEq α] in
/-- **A tree whose addresses have at most `n` steps has at most `1 + δ + ⋯ + δ^n` addresses.** -/
theorem length_addresses_le [Fintype ι] (hT : T.WellFormed) (hp : T.Partners P R) {n : Nat}
    (hlen : ∀ a ∈ T.addresses, a.length ≤ n) :
    T.addresses.length ≤ ∑ i ∈ Finset.range (n + 1), maxPositionsOnR P R ^ i := by
  classical
  rw [← List.toFinset_card_of_nodup hT.nodup,
    Finset.card_eq_sum_card_fiberwise (f := List.length) (t := Finset.range (n + 1)) fun a ha =>
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le (hlen a (List.mem_toFinset.mp (Finset.mem_coe.mp ha))))]
  exact Finset.sum_le_sum fun i _ => card_length_le hT hp i

/-- **Cutting until no repeat is left**: from a marked tree reached by cuts, with the conditions of
the lemma, cuts reach a tree without repeats that keeps the conditions and the gain, when every
closing of every tree reached has gain `0`. -/
theorem exists_cut_free {Q : Finset ((ι × Nat × ι × Nat) × List (Option Bool) × Nat × Nat)}
    {p₀ : AddressTree ι α × Marking α}
    (hgain : ∀ q, Relation.ReflTransGen (Cut K) p₀ q → ∀ g c₀ x', q.1.IsRepeat K q.2 g c₀ x' →
      gainOf (q.1.closingEdges K q.2 g c₀ x') = 0) (k : Nat) :
    ∀ (U : AddressTree ι α) (μ : Marking α), U.addresses.length = k →
      Relation.ReflTransGen (Cut K) p₀ (U, μ) → U.WellFormed → U.Partners P R →
      U.MarkingValid K μ → (∀ s, U.surplusCount K μ s U.addresses.toFinset ≤ 1) →
      (∀ a ∈ U.addresses, a ≠ [] → U.profile K μ a ∈ Q) →
      ∃ U₁ μ₁, Relation.ReflTransGen (Cut K) (U, μ) (U₁, μ₁) ∧ U₁.WellFormed ∧
        U₁.Partners P R ∧ U₁.MarkingValid K μ₁ ∧
        (∀ s, U₁.surplusCount K μ₁ s U₁.addresses.toFinset ≤ 1) ∧
        (∀ a ∈ U₁.addresses, a ≠ [] → U₁.profile K μ₁ a ∈ Q) ∧
        U₁.markedGain K μ₁ = U.markedGain K μ ∧ ∀ g c₀ x', ¬ U₁.IsRepeat K μ₁ g c₀ x' := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U μ hk hreach hU hp hm hs hprof
    by_cases hr : ∃ g c₀ x', U.IsRepeat K μ g c₀ x'
    · obtain ⟨g, c₀, x', h⟩ := hr
      have hcut : Cut K (U, μ) (U.graft g (x' :: (c₀ ++ g)), μ.graft g (x' :: (c₀ ++ g))) :=
        ⟨g, c₀, x', h, rfl⟩
      have hlt : (U.graft g (x' :: (c₀ ++ g))).addresses.length < k := hk ▸ length_graft_lt hU h
      have hs' : ∀ s, (U.graft g (x' :: (c₀ ++ g))).surplusCount K (μ.graft g (x' :: (c₀ ++ g))) s
          (U.graft g (x' :: (c₀ ++ g))).addresses.toFinset ≤ 1 := fun s => by
        rw [surplusCount_graft_addresses hU h s]
        exact hs s
      have hprof' : ∀ a ∈ (U.graft g (x' :: (c₀ ++ g))).addresses, a ≠ [] →
          (U.graft g (x' :: (c₀ ++ g))).profile K (μ.graft g (x' :: (c₀ ++ g))) a ∈ Q :=
        fun a ha ha₀ => by
          rw [profile_graft hU h ha ha₀]
          exact hprof _ (graftPre_mem ha) (graftPre_ne_nil ha ha₀)
      obtain ⟨U₁, μ₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := ih _ hlt _ _ rfl (hreach.tail hcut)
        (hU.graft h) (hp.graft h) (hm.graft hU h) hs' hprof'
      have h0 : gainOf (U.closingEdges K μ g c₀ x') = 0 := hgain _ hreach g c₀ x' h
      refine ⟨U₁, μ₁, Relation.ReflTransGen.head hcut h₁, h₂, h₃, h₄, h₅, h₆, ?_, h₈⟩
      rw [h₇, markedGain_split hU h, h0, zero_add]
    · exact ⟨U, μ, Relation.ReflTransGen.refl, hU, hp, hm, hs, hprof, rfl,
        fun g c₀ x' h' => hr ⟨g, c₀, x', h'⟩⟩

/-- **Lemma "Marked contexts" (4)** (Paper IV, Lemma 7.10): let the tree be well formed, with
links between partners, a valid marking with at most one source and at most one sink, and
profiles in a set `Q` of at most `n` profiles. If every closing of a repeat, of the tree and of
every tree obtained from it by cuts, has gain `0`, then a tree obtained by cuts has the gain of
the tree, and is a tree matching, well formed with links between partners, with a valid marking,
at most one source and at most one sink, no repeat on any branch, and at most
`1 + δ + ⋯ + δ^n` addresses, `δ` being the largest number of positions on `R` of an index. -/
theorem markedContexts_four [Fintype ι] (hT : T.WellFormed) (hp : T.Partners P R)
    (hm : T.MarkingValid K m) (hs : ∀ s, T.surplusCount K m s T.addresses.toFinset ≤ 1)
    {Q : Finset ((ι × Nat × ι × Nat) × List (Option Bool) × Nat × Nat)} {n : Nat}
    (hQ : Q.card ≤ n) (hprof : ∀ a ∈ T.addresses, a ≠ [] → T.profile K m a ∈ Q)
    (hgain : ∀ q, Relation.ReflTransGen (Cut K) (T, m) q → ∀ g c₀ x',
      q.1.IsRepeat K q.2 g c₀ x' → gainOf (q.1.closingEdges K q.2 g c₀ x') = 0) :
    ∃ T₁ m₁, Relation.ReflTransGen (Cut K) (T, m) (T₁, m₁) ∧
      IsTreeMatching P R T₁.toInteraction ∧ T₁.WellFormed ∧ T₁.Partners P R ∧
      T₁.MarkingValid K m₁ ∧ (∀ s, T₁.surplusCount K m₁ s T₁.addresses.toFinset ≤ 1) ∧
      T₁.markedGain K m₁ = T.markedGain K m ∧ (∀ g c₀ x', ¬ T₁.IsRepeat K m₁ g c₀ x') ∧
      T₁.addresses.length ≤ ∑ i ∈ Finset.range (n + 1), maxPositionsOnR P R ^ i := by
  obtain ⟨T₁, m₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
    exists_cut_free hgain _ T m rfl Relation.ReflTransGen.refl hT hp hm hs hprof
  exact ⟨T₁, m₁, h₁, h₂.isTreeMatching h₃, h₂, h₃, h₄, h₅, h₇, h₈,
    length_addresses_le h₂ h₃ fun a ha => length_le_of_noRepeat h₂ h₈ hQ h₆ ha⟩

end AddressTree

end Matchings
end Contraction
