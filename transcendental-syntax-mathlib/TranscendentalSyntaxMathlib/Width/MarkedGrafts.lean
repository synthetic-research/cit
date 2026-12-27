import TranscendentalSyntaxMathlib.Width.MarkedClosings

/-!
# Marked grafts

The tree `Γ'` of Lemma 7.10 "Marked contexts" (RES-080) of Paper IV (Resources), Section 7.5:
the tree with the subtree at `γ` replaced by the subtree at `γ'`, linked to the parent of `γ`.

* **The graft** (`AddressTree.graft`, `graftPre`, `graftPost`, `Marking.graft`): for an address `g`
  other than the root and a strict descendant `d`, the graft keeps the addresses that do not end
  with `g`, and moves each address `c ++ d` of the subtree at `d` to `c ++ g`. Each address of the
  graft has the index, the positions and the choices of the address of the tree behind it
  (`graftPre`): itself, or `c ++ d` for `c ++ g`. The paper's link of `γ'` to the parent of `γ`
  is the link of the address `g` of the graft, whose instance is that of `d`.
* **The addresses behind** (`graft_cases`, `graftPre_mem`, `graftPre_injOn`,
  `graftPre_not_mem_closing`, `exists_graftPre`, `graftPre_suffix_iff`): for a repeat, with
  `d = x' :: (c₀ ++ g)`, the addresses behind the addresses of the graft are distinct addresses of
  the tree outside the closing (`Width/MarkedClosings.lean`), every address of the tree outside the
  closing is one of them, and the order of the addresses by their ends is kept.
* **Children** (`graft_cons`): a child `y :: t` of the graft lies, through the addresses behind,
  at the child `y :: graftPre t` of the tree, with the same index, positions and record; at `g`,
  the descendant `d` has the index, the positions and the record of `g` (`IsRepeat.key`).
* **Part (1) of the lemma, for `Γ'`** (`WellFormed.graft`, `Partners.graft`,
  `length_graft_lt`): the graft is a well-formed address tree whose links join partners, a tree
  matching (`WellFormed.isTreeMatching`), with fewer addresses than the tree: those of the closing
  are gone.
* **Subtrees** (`image_graftPre_subtreeAt`): the addresses behind the subtree of the graft at an
  address are those of the subtree of the tree at the address behind it, outside the closing.

Uses, from the core: `Clause`. From this package: `Width/AddressTrees.lean` (`AddressTree` with
`addresses`, `down`, `label`, `Partners`, `up`, `WellFormed`, `WellFormed.apart`, `WellFormed.head`,
`WellFormed.nodup`, `WellFormed.siblings` and `WellFormed.tail`), `Width/MarkedClosings.lean`
(`AddressTree.closingAddresses`, `AddressTree.mem_closingAddresses`,
`AddressTree.not_descendant_suffix`, `AddressTree.not_suffix_tail` and
`AddressTree.suffix_descendant`), `Width/MarkedTrees.lean` (`AddressTree.IsRepeat`,
`AddressTree.IsRepeat.key`, `AddressTree.mem_subtreeAt`, `AddressTree.subtreeAt`, `MarkingScheme`;
`Marking` with `locals` and `record`), `Width/RouteFlows.lean` (`literalAt`) and
`Width/TreeParts.lean` (`AddressTree.take_append_length`). From Mathlib: `Finset.card_erase_of_mem`,
`Finset.card_image_of_injOn`, `Finset.card_le_card`, `Finset.erase`, `Finset.image`,
`Finset.mem_erase`, `Finset.mem_image`, `Finset.mem_sdiff`, `List.mem_toFinset`,
`List.Nodup.filter`, `List.Nodup.map_on`, `List.toFinset` and `List.toFinset_card_of_nodup`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v w x

section Shifts

variable {α : Type w} [DecidableEq α]

/-- **The address of the tree behind an address of the graft**: an address `c ++ g` of the graft
is the address `c ++ d` of the tree, and every other address is itself. -/
def graftPre (g d a : List α) : List α :=
  if g <:+ a then a.take (a.length - g.length) ++ d else a

/-- **The address in the graft of an address `c ++ d` of the tree**: `c ++ g`. -/
def graftPost (g d b : List α) : List α := b.take (b.length - d.length) ++ g

omit [DecidableEq α] in
/-- The address in the graft of `s ++ d` is `s ++ g`. -/
theorem graftPost_append (g d s : List α) : graftPost g d (s ++ d) = s ++ g := by
  rw [graftPost, AddressTree.take_append_length]

/-- The address of the tree behind `s ++ g` is `s ++ d`. -/
theorem graftPre_append (g d s : List α) : graftPre g d (s ++ g) = s ++ d := by
  simp only [graftPre, List.suffix_append, ↓reduceIte, AddressTree.take_append_length]

/-- An address that does not end with `g` stands for itself. -/
theorem graftPre_of_not {g d a : List α} (h : ¬ g <:+ a) : graftPre g d a = a := by
  simp only [graftPre, h, ↓reduceIte]

end Shifts

/-- **The marking of the graft**: each address of the graft has the choices of the address of the
tree behind it. -/
def Marking.graft {α : Type w} [DecidableEq α] (m : Marking α) (g d : List α) : Marking α where
  record a := m.record (graftPre g d a)
  locals a := m.locals (graftPre g d a)

namespace AddressTree

variable {ι : Type u} {Symbol : Type v} {α : Type w} [DecidableEq α]

/-- **The graft** of the subtree at `d` at the address `g`: the addresses of the tree that do not
end with `g`, and `c ++ g` for each address `c ++ d`, each with the index and the positions of the
address of the tree behind it. -/
def graft (T : AddressTree ι α) (g d : List α) : AddressTree ι α where
  addresses := T.addresses.filter (fun a => ¬ g <:+ a) ++
    (T.addresses.filter fun b => d <:+ b).map (graftPost g d)
  label a := T.label (graftPre g d a)
  down a := T.down (graftPre g d a)
  up a := T.up (graftPre g d a)

variable {T : AddressTree ι α}

/-- **The addresses of the graft**: those of the tree that do not end with `g`, and `s ++ g`
for each address `s ++ d` of the tree. -/
theorem mem_graft {g d a : List α} :
    a ∈ (T.graft g d).addresses ↔
      (a ∈ T.addresses ∧ ¬ g <:+ a) ∨ ∃ s, s ++ d ∈ T.addresses ∧ a = s ++ g := by
  simp only [graft, List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨b, ⟨hb, s, rfl⟩, rfl⟩
    exact ⟨s, hb, graftPost_append g d s⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s ++ d, ⟨hs, List.suffix_append s d⟩, graftPost_append g d s⟩

omit [DecidableEq α] in
/-- An address that ends `s ++ g` but does not end with `g` ends `g`. -/
theorem suffix_of_suffix_append {a s g : List α} (ha : a <:+ s ++ g) (hga : ¬ g <:+ a) :
    a <:+ g :=
  (List.suffix_or_suffix_of_suffix ha (List.suffix_append s g)).resolve_right hga

variable {g c₀ : List α} {x' : α}

/-- **The two kinds of addresses of the graft**, with the addresses of the tree behind them. -/
theorem graft_cases {a : List α} (ha : a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses) :
    (a ∈ T.addresses ∧ ¬ g <:+ a ∧ graftPre g (x' :: (c₀ ++ g)) a = a) ∨
      ∃ s, s ++ x' :: (c₀ ++ g) ∈ T.addresses ∧ a = s ++ g ∧
        graftPre g (x' :: (c₀ ++ g)) a = s ++ x' :: (c₀ ++ g) := by
  rcases mem_graft.mp ha with ⟨hT', hg'⟩ | ⟨s, hs, rfl⟩
  · exact Or.inl ⟨hT', hg', graftPre_of_not hg'⟩
  · exact Or.inr ⟨s, hs, rfl, graftPre_append g _ s⟩

/-- The address behind an address of the graft is an address of the tree. -/
theorem graftPre_mem {a : List α} (ha : a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses) :
    graftPre g (x' :: (c₀ ++ g)) a ∈ T.addresses := by
  rcases graft_cases ha with ⟨haT, -, ea⟩ | ⟨s, hs, -, ea⟩
  · rw [ea]; exact haT
  · rw [ea]; exact hs

/-- **Distinct addresses of the graft have distinct addresses behind them.** -/
theorem graftPre_injOn {a b : List α} (ha : a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses)
    (hb : b ∈ (T.graft g (x' :: (c₀ ++ g))).addresses)
    (e : graftPre g (x' :: (c₀ ++ g)) a = graftPre g (x' :: (c₀ ++ g)) b) : a = b := by
  rcases graft_cases ha with ⟨-, hga, ea⟩ | ⟨s, -, rfl, ea⟩ <;>
    rcases graft_cases hb with ⟨-, hgb, eb⟩ | ⟨t, -, rfl, eb⟩ <;> rw [ea, eb] at e
  · exact e
  · exact (hga (by rw [e]; exact (suffix_descendant g c₀ x').trans (List.suffix_append t _))).elim
  · exact (hgb (by rw [← e]; exact (suffix_descendant g c₀ x').trans (List.suffix_append s _))).elim
  · rw [List.append_cancel_right e]

/-- The address behind an address of the graft lies outside the closing. -/
theorem graftPre_not_mem_closing {a : List α}
    (ha : a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses) :
    graftPre g (x' :: (c₀ ++ g)) a ∉ T.closingAddresses g c₀ x' := by
  intro hc
  obtain ⟨-, h₁, h₂⟩ := mem_closingAddresses.mp hc
  rcases graft_cases ha with ⟨-, hga, ea⟩ | ⟨s, -, -, ea⟩
  · rw [ea] at h₁; exact hga h₁
  · rw [ea] at h₂; exact h₂ (List.suffix_append s _)

/-- **Every address of the tree outside the closing is behind an address of the graft.** -/
theorem exists_graftPre {b : List α} (hb : b ∈ T.addresses)
    (hbc : b ∉ T.closingAddresses g c₀ x') :
    ∃ a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses, graftPre g (x' :: (c₀ ++ g)) a = b := by
  by_cases hgb : g <:+ b
  · have hdb : x' :: (c₀ ++ g) <:+ b := by
      by_contra hdb
      exact hbc (mem_closingAddresses.mpr ⟨hb, hgb, hdb⟩)
    obtain ⟨s, rfl⟩ := hdb
    exact ⟨s ++ g, mem_graft.mpr (Or.inr ⟨s, hb, rfl⟩), graftPre_append g _ s⟩
  · exact ⟨b, mem_graft.mpr (Or.inl ⟨hb, hgb⟩), graftPre_of_not hgb⟩

/-- **The addresses behind keep the order of the addresses by their ends.** -/
theorem graftPre_suffix_iff {a b : List α} (ha : a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses)
    (hb : b ∈ (T.graft g (x' :: (c₀ ++ g))).addresses) :
    graftPre g (x' :: (c₀ ++ g)) a <:+ graftPre g (x' :: (c₀ ++ g)) b ↔ a <:+ b := by
  rcases graft_cases ha with ⟨-, hga, ea⟩ | ⟨s, -, rfl, ea⟩ <;>
    rcases graft_cases hb with ⟨-, hgb, eb⟩ | ⟨t, -, rfl, eb⟩ <;> rw [ea, eb]
  · constructor
    · intro h'
      have h₁ : a <:+ x' :: (c₀ ++ g) :=
        suffix_of_suffix_append h' fun hd => hga ((suffix_descendant g c₀ x').trans hd)
      have h₂ : a <:+ g :=
        (List.suffix_or_suffix_of_suffix h₁ (suffix_descendant g c₀ x')).resolve_right hga
      exact h₂.trans (List.suffix_append t g)
    · intro h'
      exact ((suffix_of_suffix_append h' hga).trans (suffix_descendant g c₀ x')).trans
        (List.suffix_append t _)
  · constructor
    · intro h'
      exact (hgb ((suffix_descendant g c₀ x').trans ((List.suffix_append s _).trans h'))).elim
    · intro h'
      exact (hgb ((List.suffix_append s g).trans h')).elim
  · rw [List.suffix_append_self_iff, List.suffix_append_self_iff]

/-- The address behind the root of the graft is the root. -/
theorem graftPre_nil (hg₀ : g ≠ []) : graftPre g (x' :: (c₀ ++ g)) [] = [] :=
  graftPre_of_not fun h' => hg₀ (List.suffix_nil.mp h')

/-- The address behind an address of the graft other than the root is not the root. -/
theorem graftPre_ne_nil {a : List α} (ha : a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses)
    (ha₀ : a ≠ []) : graftPre g (x' :: (c₀ ++ g)) a ≠ [] := by
  rcases graft_cases ha with ⟨-, -, ea⟩ | ⟨s, -, -, ea⟩
  · rw [ea]; exact ha₀
  · rw [ea]; simp

variable {V : Type x} [DecidableEq V] {K : MarkingScheme ι V} {m : Marking α}

/-- **The parent of an address of the graft lies behind the parent of the address behind it**,
up to its index: at `g`, the parent `c₀ ++ g` of the descendant has the index of the parent of
`g`. -/
theorem label_graftPre_tail (h : T.IsRepeat K m g c₀ x') {a : List α}
    (ha : a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses) (ha₀ : a ≠ []) :
    T.label (graftPre g (x' :: (c₀ ++ g)) a.tail) =
      T.label (graftPre g (x' :: (c₀ ++ g)) a).tail := by
  rcases graft_cases ha with ⟨-, hga, ea⟩ | ⟨s, -, rfl, ea⟩
  · have hgt : ¬ g <:+ a.tail := fun h' => hga (h'.trans (List.tail_suffix a))
    rw [ea, graftPre_of_not hgt]
  · rw [ea]
    cases s with
    | nil =>
      simp only [List.nil_append, List.tail_cons]
      rw [graftPre_of_not (not_suffix_tail h.2.1)]
      exact h.key.1.symm
    | cons y s =>
      simp only [List.cons_append, List.tail_cons]
      rw [graftPre_append]

/-- **A child of the graft lies at a child of the tree**: for `y :: t` in the graft, `y` followed
by the address behind `t` is an address of the tree, with the index, the positions and the record
of the address behind `y :: t`. -/
theorem graft_cons (h : T.IsRepeat K m g c₀ x') {y : α} {t : List α}
    (hw : y :: t ∈ (T.graft g (x' :: (c₀ ++ g))).addresses) :
    y :: graftPre g (x' :: (c₀ ++ g)) t ∈ T.addresses ∧
      T.label (graftPre g (x' :: (c₀ ++ g)) (y :: t)) =
        T.label (y :: graftPre g (x' :: (c₀ ++ g)) t) ∧
      T.down (graftPre g (x' :: (c₀ ++ g)) (y :: t)) =
        T.down (y :: graftPre g (x' :: (c₀ ++ g)) t) ∧
      T.up (graftPre g (x' :: (c₀ ++ g)) (y :: t)) = T.up (y :: graftPre g (x' :: (c₀ ++ g)) t) ∧
      m.record (graftPre g (x' :: (c₀ ++ g)) (y :: t)) =
        m.record (y :: graftPre g (x' :: (c₀ ++ g)) t) := by
  rcases graft_cases hw with ⟨hwT, hgw, ew⟩ | ⟨s, hs, ew', ew⟩
  · have hgt : ¬ g <:+ t := fun h' => hgw (h'.trans (List.suffix_cons y t))
    rw [ew, graftPre_of_not hgt]
    exact ⟨hwT, rfl, rfl, rfl, rfl⟩
  · rw [ew]
    cases s with
    | nil =>
      simp only [List.nil_append] at ew' ⊢
      have ht : t = g.tail := by rw [← ew']; rfl
      rw [ht, graftPre_of_not (not_suffix_tail h.2.1)]
      have hg : y :: g.tail = g := by rw [← ht]; exact ew'
      rw [hg]
      obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := h.key
      exact ⟨h.1, k₃, k₂, k₄, k₅⟩
    | cons z s =>
      simp only [List.cons_append, List.cons.injEq] at ew'
      obtain ⟨rfl, rfl⟩ := ew'
      rw [graftPre_append]
      exact ⟨hs, rfl, rfl, rfl, rfl⟩

/-- The parent of an address of the graft is an address of the graft. -/
theorem graft_tail_mem (hT : T.WellFormed) (h : T.IsRepeat K m g c₀ x') {y : α} {t : List α}
    (hw : y :: t ∈ (T.graft g (x' :: (c₀ ++ g))).addresses) :
    t ∈ (T.graft g (x' :: (c₀ ++ g))).addresses := by
  rcases graft_cases hw with ⟨hwT, hgw, -⟩ | ⟨s, hs, e, -⟩
  · exact mem_graft.mpr (Or.inl ⟨hT.tail hwT, fun h' => hgw (h'.trans (List.suffix_cons y t))⟩)
  · cases s with
    | nil =>
      simp only [List.nil_append] at e
      subst e
      exact mem_graft.mpr (Or.inl ⟨hT.tail h.1, not_suffix_tail h.2.1⟩)
    | cons z s =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact mem_graft.mpr (Or.inr ⟨s, hT.tail (hs : y :: (s ++ _) ∈ T.addresses), rfl⟩)

/-- **Part (1) of the lemma, the graft is well formed**: its addresses are distinct, the root
comes first, the parent of each address is an address, and siblings and the links at an address
keep the positions of the tree. -/
theorem WellFormed.graft (hT : T.WellFormed) (h : T.IsRepeat K m g c₀ x') :
    (T.graft g (x' :: (c₀ ++ g))).WellFormed where
  nodup := by
    refine List.nodup_append.mpr ⟨hT.nodup.filter _, (hT.nodup.filter _).map_on ?_, ?_⟩
    · intro b hb b' hb' e
      simp only [List.mem_filter, decide_eq_true_eq] at hb hb'
      obtain ⟨s, rfl⟩ := hb.2
      obtain ⟨s', rfl⟩ := hb'.2
      rw [graftPost_append, graftPost_append] at e
      rw [List.append_cancel_right e]
    · intro a ha b hb e
      simp only [List.mem_filter, decide_eq_true_eq, List.mem_map] at ha hb
      obtain ⟨b', ⟨-, s, rfl⟩, rfl⟩ := hb
      rw [graftPost_append] at e
      exact ha.2 (e ▸ List.suffix_append s g)
  head := by
    obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp hT.head
    have hg : ¬ g <:+ ([] : List α) := fun h' => h.2.1 (List.suffix_nil.mp h')
    simp [AddressTree.graft, hrest, hg]
  tail hw := graft_tail_mem hT h hw
  siblings {y y' t} hw hw' e := by
    obtain ⟨h₁, -, h₃, -⟩ := graft_cons h hw
    obtain ⟨h₁', -, h₃', -⟩ := graft_cons h hw'
    change T.down (graftPre g _ (y :: t)) = T.down (graftPre g _ (y' :: t)) at e
    rw [h₃, h₃'] at e
    exact hT.siblings h₁ h₁' e
  apart {y z t} hw := by
    obtain ⟨h₁, -, h₃, -⟩ := graft_cons h hw
    have hzt := graft_tail_mem hT h hw
    obtain ⟨z', t', e⟩ := List.exists_cons_of_ne_nil (graftPre_ne_nil hzt (List.cons_ne_nil z t))
    change T.down (graftPre g _ (y :: z :: t)) ≠ T.up (graftPre g _ (z :: t))
    rw [h₃, e]
    rw [e] at h₁
    exact hT.apart h₁

/-- **Part (1) of the lemma, the links of the graft join partners**: each is read on the link of
the tree at the child behind it. -/
theorem Partners.graft {P : ι → Clause Symbol} {R : Symbol → Prop} (hp : T.Partners P R)
    (h : T.IsRepeat K m g c₀ x') : (T.graft g (x' :: (c₀ ++ g))).Partners P R := by
  intro y t hw
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := graft_cons h hw
  obtain ⟨a, b, ha, hb, hR, hab⟩ := hp h₁
  refine ⟨a, b, ?_, ?_, hR, hab⟩
  · change literalAt P (T.label (graftPre g _ t)) (T.down (graftPre g _ (y :: t))) = some a
    rw [h₃]
    exact ha
  · change literalAt P (T.label (graftPre g _ (y :: t))) (T.up (graftPre g _ (y :: t))) = some b
    rw [h₂, h₄]
    exact hb

/-- **Part (1) of the lemma, the graft has fewer addresses**: the addresses behind its addresses
are distinct and miss `g`, an address of the closing. -/
theorem length_graft_lt (hT : T.WellFormed) (h : T.IsRepeat K m g c₀ x') :
    (T.graft g (x' :: (c₀ ++ g))).addresses.length < T.addresses.length := by
  have hG := hT.graft h
  have hgc : g ∈ T.closingAddresses g c₀ x' :=
    mem_closingAddresses.mpr ⟨h.1, List.suffix_refl g, not_descendant_suffix g c₀ x'⟩
  have hsub : (T.graft g (x' :: (c₀ ++ g))).addresses.toFinset.image
      (graftPre g (x' :: (c₀ ++ g))) ⊆ T.addresses.toFinset.erase g := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    have ha' := List.mem_toFinset.mp ha
    exact Finset.mem_erase.mpr ⟨fun e => graftPre_not_mem_closing ha' (by rw [e]; exact hgc),
      List.mem_toFinset.mpr (graftPre_mem ha')⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn fun a ha b hb e =>
      graftPre_injOn (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) e,
    Finset.card_erase_of_mem (List.mem_toFinset.mpr h.1), List.toFinset_card_of_nodup hG.nodup,
    List.toFinset_card_of_nodup hT.nodup] at hc
  have hpos : 0 < T.addresses.length := List.length_pos_of_mem h.1
  omega

/-- **The addresses behind a subtree of the graft** are those of the subtree of the tree at the
address behind its root, outside the closing. -/
theorem image_graftPre_subtreeAt {a : List α}
    (ha : a ∈ (T.graft g (x' :: (c₀ ++ g))).addresses) :
    ((T.graft g (x' :: (c₀ ++ g))).subtreeAt a).image (graftPre g (x' :: (c₀ ++ g))) =
      T.subtreeAt (graftPre g (x' :: (c₀ ++ g)) a) \ (T.closingAddresses g c₀ x').toFinset := by
  ext b'
  simp only [Finset.mem_image, mem_subtreeAt, Finset.mem_sdiff, List.mem_toFinset]
  constructor
  · rintro ⟨b, ⟨hb, hab⟩, rfl⟩
    exact ⟨⟨graftPre_mem hb, (graftPre_suffix_iff ha hb).mpr hab⟩, graftPre_not_mem_closing hb⟩
  · rintro ⟨⟨hb', hab'⟩, hbc⟩
    obtain ⟨b, hb, rfl⟩ := exists_graftPre hb' hbc
    exact ⟨b, ⟨hb, (graftPre_suffix_iff ha hb).mp hab'⟩, rfl⟩

end AddressTree

end Matchings
end Contraction
