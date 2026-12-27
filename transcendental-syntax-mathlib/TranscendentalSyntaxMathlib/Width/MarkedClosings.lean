import TranscendentalSyntaxMathlib.Width.MarkedTrees
import TranscendentalSyntaxMathlib.Width.TreeParts

/-!
# Marked closings

The closing `Γ°` of Lemma 7.10 "Marked contexts" (RES-080) of Paper IV (Resources), Section 7.5,
with its marking, and the half of part (2) of the lemma that concerns it, on the marked address
trees of `Width/MarkedTrees.lean`.

* **The closing** (`closingAddresses`, `closingParent`, `closingEdges`): for a repeat, an address
  `g` and a strict descendant `x' :: (c₀ ++ g)` with one profile, the closing has the instances of
  the tree at the addresses that end with `g` but not with the descendant; these are the
  addresses `c ++ g` for the addresses `c` of the context `T.context g c₀ x'`, the instances of
  `T.closing g c₀ x'` (`append_mem_closingAddresses`). Each of them keeps its chosen local edges
  and the link to its parent with its record, except `g`, whose link goes instead to the parent
  `c₀ ++ g` of the descendant, at the position of the descendant's link: the paper's new link from
  the occurrence of `r` in `γ₀` to the occurrence of `r'` in `γ`. It carries the record of `g`,
  the common record, read on the link edges of `g`, which are those of the descendant
  (`IsRepeat.pairEdges_eq`). When `c₀ = []`, both ends of the new link lie at `g`.
* **Degrees** (`countAt_closingEdges`, `countAt_closingEdges_eq`): each local vertex of the closing
  meets as many chosen edges, leaving and entering, as in the tree: at `c₀ ++ g` the record of `g`
  takes the place of the equal record of the descendant, and at `g` it stays on the side `true`.
* **No sources or sinks, balance** (`surplusCount_closing`, `closing_balanced`): the sources of the
  subtree at `g` are those of the closing and those of the subtree at the descendant, which has as
  many, so the closing has none, nor sinks; as the marking is valid, at each of its local vertices
  as many chosen edges enter as leave.
* **Gain** (`gainOf_closingEdges`): the gain of the closing is the sum of the gains of its
  addresses, `g` with its record.

Uses, from this package: `Width/AddressTrees.lean` (`AddressTree` with `addresses`, `label`,
`WellFormed` and `WellFormed.nodup`), `Width/MarkedTrees.lean` (`AddressTree.degree`,
`AddressTree.degree_eq`, `AddressTree.IsRepeat`, `AddressTree.IsRepeat.recordAt_eq`,
`AddressTree.IsRepeat.surplusCount_eq`, `AddressTree.localsAt`, `AddressTree.MarkingValid`,
`AddressTree.MarkingValid.degree_le`, `AddressTree.mem_subtreeAt`, `AddressTree.ownGain`,
`AddressTree.recordAt`, `AddressTree.subtreeAt`, `AddressTree.surplusAt`,
`AddressTree.surplusCount`, `countAt`, `countAt_append`, `countAt_flatMap_placeLink`,
`countAt_flatMap_placeLocal`, `gainOf`, `gainOf_append`, `gainOf_flatMap`, `gainOf_map_placeLink`,
`gainOf_map_placeLocal`, `Marking`, `MarkingScheme`, `MarkingScheme.vertices`, `placeLink` and
`placeLocal`) and `Width/TreeParts.lean` (`AddressTree.context` and `AddressTree.mem_context`). From
Mathlib: `add_assoc`, `AddCommMonoid`, `Disjoint`, `List.mem_toFinset`, `List.Nodup.filter`,
`List.sum_toFinset`, `List.toFinset`, `List.toFinset_filter`; `Finset` with `add_sum_erase`,
`card_eq_zero`, `disjoint_left`, `erase`, `filter_filter`, `mem_erase`, `mem_filter`, `mem_union`,
`notMem_empty`, `sum_add_distrib`, `sum_congr`, `sum_eq_zero_iff`, `sum_filter` and `sum_union`.
-/

namespace Contraction
namespace Matchings

universe u w x

/-- **Two sums that agree away from two points**, and whose values at the two points add up to
the same, are equal. -/
theorem sum_congr_of_pair {β M : Type*} [AddCommMonoid M] {A : Finset β}
    {x y : β} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) {f f' : β → M}
    (h : ∀ a ∈ A, a ≠ x → a ≠ y → f a = f' a) (hs : f x + f y = f' x + f' y) :
    ∑ a ∈ A, f a = ∑ a ∈ A, f' a := by
  classical
  have hy' : y ∈ A.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  rw [← Finset.add_sum_erase A f hx, ← Finset.add_sum_erase A f' hx,
    ← Finset.add_sum_erase _ f hy', ← Finset.add_sum_erase _ f' hy', ← add_assoc, ← add_assoc,
    hs]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨hay, ha'⟩ := Finset.mem_erase.mp ha
  obtain ⟨hax, ha''⟩ := Finset.mem_erase.mp ha'
  exact h a ha'' hax hay

namespace AddressTree

variable {ι : Type u} {α : Type w} {V : Type x} [DecidableEq α] [DecidableEq V]

section Closing

variable (K : MarkingScheme ι V) (T : AddressTree ι α) (m : Marking α) (g c₀ : List α) (x' : α)

/-- **The addresses of the closing**: those that end with `g` but not with the descendant
`x' :: (c₀ ++ g)`. -/
def closingAddresses : List (List α) :=
  T.addresses.filter fun a => g <:+ a ∧ ¬ x' :: (c₀ ++ g) <:+ a

/-- **The other end of the link of an address of the closing**: the parent `c₀ ++ g` of the
descendant for `g`, on the new link, and the parent of every other address. -/
def closingParent (a : List α) : List α := if a = g then c₀ ++ g else a.tail

/-- **The chosen edges of the closing**, placed at the addresses of the tree: the chosen local
edges of its addresses, and the record of each of its addresses on its link, the record of `g` on
the new link from `c₀ ++ g`. -/
def closingEdges : List ((List α × V) × (List α × V) × Int) :=
  ((T.closingAddresses g c₀ x').flatMap fun a => (T.localsAt K m a).map (placeLocal a)) ++
    (T.closingAddresses g c₀ x').flatMap fun a =>
      (T.recordAt K m a).map (placeLink (closingParent g c₀ a) a)

end Closing

variable {K : MarkingScheme ι V} {T : AddressTree ι α} {m : Marking α} {g c₀ : List α} {x' : α}

omit [DecidableEq V] in
/-- The addresses of the closing are those of the tree that end with `g` and not with
`x' :: (c₀ ++ g)`. -/
theorem mem_closingAddresses {a : List α} :
    a ∈ T.closingAddresses g c₀ x' ↔ a ∈ T.addresses ∧ g <:+ a ∧ ¬ x' :: (c₀ ++ g) <:+ a := by
  simp [closingAddresses]

omit [DecidableEq V] in
/-- **The addresses of the closing are those of the context**, `c` read at the address `c ++ g` of
the tree: the instances of `T.closing g c₀ x'`. -/
theorem append_mem_closingAddresses (hT : T.WellFormed) (hg : g ∈ T.addresses) {c : List α} :
    c ++ g ∈ T.closingAddresses g c₀ x' ↔ c ∈ (T.context g c₀ x').addresses := by
  rw [mem_closingAddresses, mem_context hT hg]
  have e : x' :: (c₀ ++ g) = (x' :: c₀) ++ g := rfl
  rw [e, List.suffix_append_self_iff]
  simp

omit [DecidableEq V] [DecidableEq α] in
/-- The descendant does not end the address `g`, being longer. -/
theorem not_descendant_suffix (g c₀ : List α) (x' : α) : ¬ x' :: (c₀ ++ g) <:+ g := by
  intro h
  have := h.length_le
  simp only [List.length_cons, List.length_append] at this
  omega

omit [DecidableEq V] [DecidableEq α] in
/-- The address `g` ends its descendant `x' :: (c₀ ++ g)`. -/
theorem suffix_descendant (g c₀ : List α) (x' : α) : g <:+ x' :: (c₀ ++ g) :=
  (List.suffix_append c₀ g).trans (List.suffix_cons x' _)

omit [DecidableEq V] in
/-- The addresses of the closing are distinct. -/
theorem nodup_closingAddresses (hT : T.addresses.Nodup) : (T.closingAddresses g c₀ x').Nodup :=
  hT.filter _

omit [DecidableEq V] [DecidableEq α] in
/-- An address other than the root does not end its parent, being longer. -/
theorem not_suffix_tail {g : List α} (hg : g ≠ []) : ¬ g <:+ g.tail := by
  intro h
  have := h.length_le
  obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hg
  simp only [List.tail_cons, List.length_cons] at this
  omega

/-- **The degree of a local vertex of the closing**: its chosen local edges and the record of its
address on the side `true`, and the records of the addresses whose links reach it on the side
`false`. -/
theorem countAt_closingEdges (hT : T.addresses.Nodup) (s : Bool) (c : List α) (v : V) :
    countAt s (T.closingEdges K m g c₀ x') (c, v) =
      (if c ∈ T.closingAddresses g c₀ x' then
          countAt s (T.localsAt K m c) v + countAt s (T.recordAt K m c) (true, v) else 0) +
        ∑ a ∈ (T.closingAddresses g c₀ x').toFinset with closingParent g c₀ a = c,
          countAt s (T.recordAt K m a) (false, v) := by
  rw [closingEdges, countAt_append, countAt_flatMap_placeLocal s (nodup_closingAddresses hT),
    countAt_flatMap_placeLink s (nodup_closingAddresses hT)]
  split_ifs <;> omega

/-- **A local vertex of the closing meets the chosen edges it meets in the tree**, in number and
direction: at `c₀ ++ g` the record of `g` replaces the equal record of the descendant. -/
theorem countAt_closingEdges_eq (hT : T.WellFormed) (h : T.IsRepeat K m g c₀ x') {c : List α}
    (hc : c ∈ T.closingAddresses g c₀ x') (s : Bool) (v : V) :
    countAt s (T.closingEdges K m g c₀ x') (c, v) = T.degree K m s c v := by
  obtain ⟨hcT, hgc, hdc⟩ := mem_closingAddresses.mp hc
  have hg₀ : g ≠ [] := h.2.1
  have hc₀ : c ≠ [] := fun e => hg₀ (List.suffix_nil.mp (e ▸ hgc))
  have hsum : (∑ a ∈ (T.closingAddresses g c₀ x').toFinset with closingParent g c₀ a = c,
      countAt s (T.recordAt K m a) (false, v)) =
      ∑ a ∈ T.addresses.toFinset with a ≠ [] ∧ a.tail = c,
        countAt s (T.recordAt K m a) (false, v) := by
    rw [closingAddresses, List.toFinset_filter, Finset.filter_filter, Finset.sum_filter,
      Finset.sum_filter]
    refine sum_congr_of_pair (List.mem_toFinset.mpr h.1) (List.mem_toFinset.mpr h.2.2.1)
      (fun e => not_descendant_suffix g c₀ x' (e ▸ List.suffix_refl g))
      (fun a _ hag had => ?_) ?_
    · have hiff : (decide (g <:+ a ∧ ¬ x' :: (c₀ ++ g) <:+ a) = true ∧
          closingParent g c₀ a = c) ↔ (a ≠ [] ∧ a.tail = c) := by
        simp only [closingParent, hag, ↓reduceIte, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hga, -⟩, ht⟩
          exact ⟨fun e => hg₀ (List.suffix_nil.mp (e ▸ hga)), ht⟩
        · rintro ⟨ha0, ht⟩
          obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil ha0
          simp only [List.tail_cons] at ht
          subst ht
          refine ⟨⟨hgc.trans (List.suffix_cons y _), fun hd => ?_⟩, rfl⟩
          rcases List.suffix_cons_iff.mp hd with e | hd'
          · exact had e.symm
          · exact hdc hd'
      simp only [hiff]
    · have hgt : ¬ (g ≠ [] ∧ g.tail = c) := fun ⟨_, e⟩ => not_suffix_tail hg₀ (e ▸ hgc)
      have hgg : (decide (g <:+ g ∧ ¬ x' :: (c₀ ++ g) <:+ g) = true ∧
          closingParent g c₀ g = c) ↔ c₀ ++ g = c := by
        simp [closingParent, not_descendant_suffix]
      have hdd : ¬ (decide (g <:+ x' :: (c₀ ++ g) ∧
          ¬ x' :: (c₀ ++ g) <:+ x' :: (c₀ ++ g)) = true ∧
          closingParent g c₀ (x' :: (c₀ ++ g)) = c) := by
        simp
      have hd' : (x' :: (c₀ ++ g) ≠ [] ∧ (x' :: (c₀ ++ g)).tail = c) ↔ c₀ ++ g = c := by
        simp
      simp only [hgt, hgg, hdd, hd', h.recordAt_eq, ↓reduceIte]
      split_ifs <;> simp
  rw [countAt_closingEdges hT.nodup, degree_eq hT.nodup, hsum]
  simp only [hc, hcT, ne_eq, hc₀, not_false_eq_true, and_self, ↓reduceIte]
  omega

/-- **The closing has no sources and no sinks**: in a repeat, the sources of the subtree at `g`
are those of the closing and those of the subtree at the descendant, which has as many; and
likewise the sinks. -/
theorem surplusCount_closing (h : T.IsRepeat K m g c₀ x') (s : Bool) :
    T.surplusCount K m s (T.closingAddresses g c₀ x').toFinset = 0 := by
  have hsplit : T.subtreeAt g =
      (T.closingAddresses g c₀ x').toFinset ∪ T.subtreeAt (x' :: (c₀ ++ g)) := by
    ext a
    simp only [mem_subtreeAt, Finset.mem_union, List.mem_toFinset, mem_closingAddresses]
    constructor
    · rintro ⟨ha, hga⟩
      by_cases hd : x' :: (c₀ ++ g) <:+ a
      · exact Or.inr ⟨ha, hd⟩
      · exact Or.inl ⟨ha, hga, hd⟩
    · rintro (⟨ha, hga, -⟩ | ⟨ha, hd⟩)
      · exact ⟨ha, hga⟩
      · exact ⟨ha, (suffix_descendant g c₀ x').trans hd⟩
  have hdisj : Disjoint (T.closingAddresses g c₀ x').toFinset (T.subtreeAt (x' :: (c₀ ++ g))) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    exact (mem_closingAddresses.mp (List.mem_toFinset.mp ha)).2.2 (mem_subtreeAt.mp ha').2
  have := h.surplusCount_eq s
  rw [hsplit] at this
  unfold surplusCount at this ⊢
  rw [Finset.sum_union hdisj] at this
  omega

/-- **Part (2) of the lemma, balance**: at each local vertex of the closing of a repeat, for a
valid marking, as many chosen edges enter as leave. -/
theorem closing_balanced (hT : T.WellFormed) (hm : T.MarkingValid K m)
    (h : T.IsRepeat K m g c₀ x') {c : List α} (hc : c ∈ T.closingAddresses g c₀ x') {v : V}
    (hv : v ∈ K.vertices (T.label c)) :
    countAt false (T.closingEdges K m g c₀ x') (c, v) =
      countAt true (T.closingEdges K m g c₀ x') (c, v) := by
  rw [countAt_closingEdges_eq hT h hc, countAt_closingEdges_eq hT h hc]
  have hcT := (mem_closingAddresses.mp hc).1
  have h₀ := hm.degree_le c hcT v hv false
  have h₁ := hm.degree_le c hcT v hv true
  have hz : ∀ s, v ∉ T.surplusAt K m s c := by
    intro s hs
    have h0 := surplusCount_closing h s
    unfold surplusCount at h0
    have hc0 := (Finset.sum_eq_zero_iff.mp h0) c (List.mem_toFinset.mpr hc)
    rw [Finset.card_eq_zero] at hc0
    rw [hc0] at hs
    exact Finset.notMem_empty v hs
  have hf := hz false
  have ht := hz true
  simp only [surplusAt, Finset.mem_filter, List.mem_toFinset, Bool.not_false, Bool.not_true,
    not_and] at hf ht
  have hf' := hf hv
  have ht' := ht hv
  omega

omit [DecidableEq V] in
/-- **The gain of the closing** is the sum of the gains of its addresses, `g` with its record on
the new link. -/
theorem gainOf_closingEdges (hT : T.addresses.Nodup) (hg₀ : g ≠ []) :
    gainOf (T.closingEdges K m g c₀ x') =
      ∑ a ∈ (T.closingAddresses g c₀ x').toFinset, T.ownGain K m a := by
  rw [closingEdges, gainOf_append, gainOf_flatMap, gainOf_flatMap]
  simp only [gainOf_map_placeLocal, gainOf_map_placeLink]
  rw [← List.sum_toFinset _ (nodup_closingAddresses hT),
    ← List.sum_toFinset _ (nodup_closingAddresses hT), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hga : g <:+ a := (mem_closingAddresses.mp (List.mem_toFinset.mp ha)).2.1
  have ha0 : a ≠ [] := fun e => hg₀ (List.suffix_nil.mp (e ▸ hga))
  simp [ownGain, ha0]

end AddressTree

end Matchings
end Contraction
