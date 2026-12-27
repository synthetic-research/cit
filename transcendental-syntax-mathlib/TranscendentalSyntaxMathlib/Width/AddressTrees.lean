import TranscendentalSyntax.Interactions.Slots
import TranscendentalSyntaxMathlib.Width.Cells
import TranscendentalSyntaxMathlib.Width.RouteFlows

/-!
# Address trees

The tree matchings that the proof of Proposition 7.5 (RES-075) of Paper IV (Resources) builds,
Section 7.2 ("Small witnesses") and Appendix A.6: the copies of a matching along its reduced walks
(the tree covering), and the trees whose summaries are computed from the leaves up. Both are given
here by their addresses.

* **Address trees** (`AddressTree`): a list of addresses, each a list of steps with the last step
  first, so that the parent of `x :: t` is `t` and the root is `[]`; the index of the instance at
  each address; and, for each address other than the root, the positions of the link to its
  parent, `down` in the parent and `up` in the address itself. The interaction of an address tree
  (`AddressTree.toInteraction`) has an instance for each address, numbered by its place in the
  list, and a link from each address other than the root to its parent, which is not the address
  itself (`tail_ne_self`).
* **Well-formed address trees** (`AddressTree.WellFormed`): the addresses are distinct, the root
  comes first, the parent of an address is an address, two children of one address are linked at
  two positions of it, and an address is linked to its children at positions other than the one of
  its link to its parent.
* **They are tree matchings** (`AddressTree.WellFormed.isTreeMatching`), when each link joins two
  partners on `R`: the links are disjoint, every instance is reached from the root along the
  parents, and the link of an address to its parent is a bridge, as it leaves out the addresses
  that extend it.
* **Ground unifiers are families** (`AddressTree.WellFormed.hasGroundUnifier_iff`): a ground
  unifier within height `d` of the interaction is a family of ground substitutions, one for each
  address, that solves the equation of each link and gives every argument on `R` height at most `d`
  (`AddressTree.FamilyWithin`); the variable `y` of the instance at the address `a` is `slot i y`
  for the number `i` of `a`.

Uses, from the core: `Interaction` with `literal`, `links`, `endpoints`, `equations`, `Adjacent`,
`Reaches`, `IsBridge`, `IsTree`, `removeLink`, `Interaction.adjacent_removeLink`,
`Interaction.endpoints_nodup_iff`, `Interaction.solves_equations_iff`,
`Interaction.argument_eq_some`, `Interaction.inst_lt_of_literal_eq_some`; `slot`, `unslot`,
`unslot_slot`; `Term.subst_rename`, `Term.Absent`; `ProtectedFork.height`;
`FiniteUnification.Solves`. From this package: `Width/Cells.lean` (`HasGroundUnifier`),
`Width/RouteFlows.lean` (`literalAt`, `literal_eq_literalAt`, `exists_of_literal_eq_some`) and
`Width/Matchings.lean` (`IsMatching`, `Connected`, `IsTreeMatching`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork FiniteUnification

universe u v w

/-- **An address tree**: its addresses, lists of steps with the last step first, so that the parent
of `x :: t` is `t` and the root is `[]`; the index `label a` of the instance at the address `a`;
and, for an address other than the root, the positions of the link to its parent, `down a` in the
parent and `up a` in the address itself. -/
structure AddressTree (ι : Type u) (α : Type w) where
  /-- The addresses, numbered by their places in the list. -/
  addresses : List (List α)
  /-- The index of the instance at each address. -/
  label : List α → ι
  /-- The position, in the parent, of the link of an address to its parent. -/
  down : List α → Nat
  /-- The position, in an address, of its link to its parent. -/
  up : List α → Nat

namespace AddressTree

variable {ι : Type u} {Symbol : Type v} {α : Type w} [DecidableEq α]

section Interaction

variable (T : AddressTree ι α)

/-- The number of an address: its place in the list. -/
def index (a : List α) : Nat := T.addresses.idxOf a

/-- The link of an address other than the root to its parent. -/
def linkOf : List α → Option Link
  | [] => none
  | x :: t => some (⟨T.index t, T.down (x :: t)⟩, ⟨T.index (x :: t), T.up (x :: t)⟩)

/-- **The interaction of an address tree**: an instance for each address, of its index, numbered
by its place in the list, and a link from each address other than the root to its parent. -/
def toInteraction : TranscendentalSyntax.Interaction ι where
  instances := T.addresses.map T.label
  links := T.addresses.filterMap T.linkOf

/-- **Well-formed address trees**: the addresses are distinct, the root comes first, the parent of
an address is an address, two children of one address are linked at two positions of it, and an
address is linked to its children at positions other than the one of its link to its parent. -/
structure WellFormed : Prop where
  nodup : T.addresses.Nodup
  head : T.addresses.head? = some []
  tail : ∀ {x : α} {t : List α}, x :: t ∈ T.addresses → t ∈ T.addresses
  siblings : ∀ {x x' : α} {t : List α}, x :: t ∈ T.addresses → x' :: t ∈ T.addresses →
    T.down (x :: t) = T.down (x' :: t) → x = x'
  apart : ∀ {x y : α} {t : List α}, x :: y :: t ∈ T.addresses →
    T.down (x :: y :: t) ≠ T.up (y :: t)

/-- **Each link joins two partners on `R`**: the literals at the two positions of the link of each
address to its parent are complementary, of a symbol in `R`. -/
def Partners (P : ι → Clause Symbol) (R : Symbol → Prop) : Prop :=
  ∀ {x : α} {t : List α}, x :: t ∈ T.addresses → ∃ a b,
    literalAt P (T.label t) (T.down (x :: t)) = some a ∧
      literalAt P (T.label (x :: t)) (T.up (x :: t)) = some b ∧ R a.symbol ∧ a.Complementary b

end Interaction

variable {T : AddressTree ι α}

/-! ## Numbers of addresses -/

theorem index_lt {a : List α} (h : a ∈ T.addresses) : T.index a < T.addresses.length :=
  List.idxOf_lt_length_of_mem h

theorem getElem_index {a : List α} (h : a ∈ T.addresses) :
    T.addresses[T.index a]'(index_lt h) = a :=
  List.getElem_idxOf (index_lt h)

theorem index_inj {a b : List α} (ha : a ∈ T.addresses) (hb : b ∈ T.addresses)
    (e : T.index a = T.index b) : a = b := by
  have h₁ := getElem_index ha
  have h₂ := getElem_index hb
  simp only [e] at h₁
  exact h₁.symm.trans h₂

theorem WellFormed.index_getElem (hT : T.WellFormed) {i : Nat} (hi : i < T.addresses.length) :
    T.index T.addresses[i] = i :=
  hT.nodup.idxOf_getElem i hi

omit [DecidableEq α] in
theorem WellFormed.root_mem (hT : T.WellFormed) : [] ∈ T.addresses := by
  obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.mp hT.head
  rw [hys]
  exact List.mem_cons_self

theorem WellFormed.index_root (hT : T.WellFormed) : T.index [] = 0 := by
  obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.mp hT.head
  rw [index, hys]
  exact List.idxOf_cons_self

omit [DecidableEq α] in
theorem WellFormed.getElem_zero (hT : T.WellFormed) (h : 0 < T.addresses.length) :
    T.addresses[0] = [] := by
  obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.mp hT.head
  simp only [hys, List.getElem_cons_zero]

/-! ## Literals and links of the interaction -/

theorem instances_getElem?_index {a : List α} (h : a ∈ T.addresses) :
    T.toInteraction.instances[T.index a]? = some (T.label a) := by
  simp only [toInteraction, List.getElem?_map, List.getElem?_eq_getElem (index_lt h),
    getElem_index h, Option.map_some]

@[simp] theorem length_instances : T.toInteraction.instances.length = T.addresses.length :=
  List.length_map _

/-- The literal at an occurrence of the instance at the address `a` is the literal of the clause
of its index. -/
theorem literal_index {P : ι → Clause Symbol} {a : List α} (h : a ∈ T.addresses) (p : Nat) :
    T.toInteraction.literal P ⟨T.index a, p⟩ = literalAt P (T.label a) p :=
  literal_eq_literalAt (instances_getElem?_index h)

/-- An occurrence with a literal is an occurrence of the instance at some address. -/
theorem exists_of_literal_eq_some {P : ι → Clause Symbol} (hT : T.WellFormed) {o : Occurrence}
    {b : Literal Symbol} (h : T.toInteraction.literal P o = some b) :
    ∃ a ∈ T.addresses, o = ⟨T.index a, o.pos⟩ ∧ literalAt P (T.label a) o.pos = some b := by
  have hlt : o.inst < T.addresses.length := by
    have := Interaction.inst_lt_of_literal_eq_some h
    simpa using this
  refine ⟨T.addresses[o.inst], List.getElem_mem hlt, ?_, ?_⟩
  · rw [hT.index_getElem hlt]
  · have e : o = ⟨T.index T.addresses[o.inst], o.pos⟩ := by rw [hT.index_getElem hlt]
    rw [← literal_index (List.getElem_mem hlt), ← e]
    exact h

theorem mem_links {l : Link} : l ∈ T.toInteraction.links ↔ ∃ x t, x :: t ∈ T.addresses ∧
    l = (⟨T.index t, T.down (x :: t)⟩, ⟨T.index (x :: t), T.up (x :: t)⟩) := by
  simp only [toInteraction, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hl⟩
    cases a with
    | nil => simp [linkOf] at hl
    | cons x t =>
      simp only [linkOf, Option.some.injEq] at hl
      exact ⟨x, t, ha, hl.symm⟩
  · rintro ⟨x, t, ha, rfl⟩
    exact ⟨x :: t, ha, rfl⟩

theorem linkOf_mem {x : α} {t : List α} (h : x :: t ∈ T.addresses) :
    ((⟨T.index t, T.down (x :: t)⟩, ⟨T.index (x :: t), T.up (x :: t)⟩) : Link) ∈
      T.toInteraction.links :=
  mem_links.mpr ⟨x, t, h, rfl⟩

/-! ## Address trees are tree matchings -/

/-- The links of a well-formed address tree are disjoint. -/
theorem WellFormed.endpoints_nodup (hT : T.WellFormed) : T.toInteraction.endpoints.Nodup := by
  rw [Interaction.endpoints_nodup_iff]
  constructor
  · intro l hl
    obtain ⟨x, t, ha, rfl⟩ := mem_links.mp hl
    intro e
    have e' : T.index t = T.index (x :: t) := congrArg Occurrence.inst e
    have := index_inj (hT.tail ha) ha e'
    exact absurd (congrArg List.length this) (by simp)
  · change (T.addresses.filterMap T.linkOf).Pairwise _
    rw [List.pairwise_filterMap]
    refine hT.nodup.imp_of_mem fun {w w'} hw hw' hne => ?_
    intro l hl l' hl'
    cases w with
    | nil => simp [linkOf] at hl
    | cons x t =>
      cases w' with
      | nil => simp [linkOf] at hl'
      | cons x' t' =>
        simp only [linkOf, Option.some.injEq] at hl hl'
        subst hl hl'
        have ht := hT.tail hw
        have ht' := hT.tail hw'
        refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
        · have e₁ : T.index t = T.index t' := congrArg Occurrence.inst e
          have e₂ : T.down (x :: t) = T.down (x' :: t') := congrArg Occurrence.pos e
          have htt := index_inj ht ht' e₁
          subst htt
          exact hne (by rw [hT.siblings hw hw' e₂])
        · have e₁ : T.index t = T.index (x' :: t') := congrArg Occurrence.inst e
          have e₂ : T.down (x :: t) = T.up (x' :: t') := congrArg Occurrence.pos e
          have htt := index_inj ht hw' e₁
          subst htt
          exact hT.apart hw e₂
        · have e₁ : T.index (x :: t) = T.index t' := congrArg Occurrence.inst e
          have e₂ : T.up (x :: t) = T.down (x' :: t') := congrArg Occurrence.pos e
          have htt := index_inj hw ht' e₁
          subst htt
          exact hT.apart hw' e₂.symm
        · have e₁ : T.index (x :: t) = T.index (x' :: t') := congrArg Occurrence.inst e
          exact hne (index_inj hw hw' e₁)

/-- **A well-formed address tree whose links join partners is a matching.** -/
theorem WellFormed.isMatching {P : ι → Clause Symbol} {R : Symbol → Prop} (hT : T.WellFormed)
    (hp : T.Partners P R) : IsMatching P R T.toInteraction where
  partners l hl := by
    obtain ⟨x, t, ha, rfl⟩ := mem_links.mp hl
    obtain ⟨a, b, h₁, h₂, hR, hab⟩ := hp ha
    exact ⟨a, b, by rw [literal_index (hT.tail ha)]; exact h₁,
      by rw [literal_index ha]; exact h₂, hR, hab⟩
  disjoint := hT.endpoints_nodup

/-- Every address is reached from the root along the parents. -/
theorem WellFormed.reaches_index (hT : T.WellFormed) :
    ∀ {a : List α}, a ∈ T.addresses → T.toInteraction.Reaches 0 (T.index a)
  | [], _ => by
    rw [hT.index_root]
    exact .refl 0
  | x :: t, h => .tail (hT.reaches_index (hT.tail h))
      ⟨_, linkOf_mem h, Or.inl ⟨rfl, rfl⟩⟩

/-- **A well-formed address tree is connected.** -/
theorem WellFormed.connected (hT : T.WellFormed) : Connected T.toInteraction := by
  refine ⟨?_, fun n hn => ?_⟩
  · intro e
    have h := hT.root_mem
    have : T.addresses = [] := List.map_eq_nil_iff.mp e
    rw [this] at h
    exact List.not_mem_nil h
  · rw [length_instances] at hn
    have := hT.reaches_index (List.getElem_mem hn)
    rwa [hT.index_getElem hn] at this

/-- Without the link of an address `w` to its parent, no address that extends `w` is reached from
the root. -/
theorem WellFormed.not_reaches_removeLink (hT : T.WellFormed) {x : α} {t : List α} {m : Nat}
    (h : (T.toInteraction.removeLink
      (⟨T.index t, T.down (x :: t)⟩, ⟨T.index (x :: t), T.up (x :: t)⟩)).Reaches 0 m) :
    ∀ hm : m < T.addresses.length, ¬ (x :: t) <:+ T.addresses[m] := by
  induction h with
  | refl =>
    intro hm hs
    rw [hT.getElem_zero hm] at hs
    exact absurd (List.IsSuffix.length_le hs) (by simp)
  | @tail m k _ hadj ih =>
    intro hk hs
    obtain ⟨l', hl', hne, hdir⟩ := Interaction.adjacent_removeLink.mp hadj
    obtain ⟨x', t', hw', rfl⟩ := mem_links.mp hl'
    have ht' := hT.tail hw'
    rcases hdir with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only at h₁ h₂
      subst h₁ h₂
      rw [getElem_index hw'] at hs
      rcases List.suffix_cons_iff.mp hs with e | hs'
      · injection e with e₁ e₂
        subst e₁ e₂
        exact hne rfl
      · exact ih (index_lt ht') (by rw [getElem_index ht']; exact hs')
    · simp only at h₁ h₂
      subst h₁ h₂
      rw [getElem_index ht'] at hs
      exact ih (index_lt hw') (by rw [getElem_index hw']; exact hs.trans (List.suffix_cons _ _))

/-- **A well-formed address tree is a tree**: the link of each address to its parent is a bridge,
as without it the address is not reached from the root. -/
theorem WellFormed.isTree (hT : T.WellFormed) : T.toInteraction.IsTree := by
  intro l hl
  refine ⟨hl, ?_⟩
  obtain ⟨x, t, hw, rfl⟩ := mem_links.mp hl
  refine ⟨T.index (x :: t), by rw [length_instances]; exact index_lt hw, fun h => ?_⟩
  exact hT.not_reaches_removeLink h (index_lt hw) (by rw [getElem_index hw])

/-- **A well-formed address tree whose links join partners is a tree matching.** -/
theorem WellFormed.isTreeMatching {P : ι → Clause Symbol} {R : Symbol → Prop}
    (hT : T.WellFormed) (hp : T.Partners P R) : IsTreeMatching P R T.toInteraction :=
  ⟨hT.isMatching hp, hT.connected, hT.isTree⟩

/-! ## Ground unifiers as families -/

/-- **A family within height `d`**: a ground substitution `F a` for each address `a`, solving the
equation of the link of each address to its parent, under which every argument on `R` of every
address has height at most `d`. -/
structure FamilyWithin (P : ι → Clause Symbol) (R : Symbol → Prop) (T : AddressTree ι α)
    (d : Nat) (F : List α → Nat → Term Symbol) : Prop where
  ground : ∀ a y z, Term.Absent z (F a y)
  links : ∀ {x : α} {t : List α}, x :: t ∈ T.addresses → ∀ {b b' : Literal Symbol},
    literalAt P (T.label t) (T.down (x :: t)) = some b →
      literalAt P (T.label (x :: t)) (T.up (x :: t)) = some b' →
        b.arg.subst (F t) = b'.arg.subst (F (x :: t))
  heights : ∀ {a : List α}, a ∈ T.addresses → ∀ {p : Nat} {b : Literal Symbol},
    literalAt P (T.label a) p = some b → R b.symbol → height (b.arg.subst (F a)) ≤ d

/-- **Ground unifiers are families**: the interaction of a well-formed address tree has a ground
unifier within height `d` exactly when the tree has a family within height `d`. -/
theorem WellFormed.hasGroundUnifier_iff {P : ι → Clause Symbol} {R : Symbol → Prop} {d : Nat}
    (hT : T.WellFormed) :
    HasGroundUnifier P R T.toInteraction d ↔ ∃ F, FamilyWithin P R T d F := by
  constructor
  · rintro ⟨σ, hσ, hg, hh⟩
    refine ⟨fun a y => σ (slot (T.index a) y), ⟨fun a y z => hg _ z, ?_, ?_⟩⟩
    · intro x t hw b b' hb hb'
      have hl := linkOf_mem hw
      have e := Interaction.solves_equations_iff.mp hσ _ hl _ _
        (Interaction.argument_eq_some.mpr ⟨b, by rw [literal_index (hT.tail hw)]; exact hb, rfl⟩)
        (Interaction.argument_eq_some.mpr ⟨b', by rw [literal_index hw]; exact hb', rfl⟩)
      simpa only [Term.subst_rename] using e
    · intro a ha p b hb hR
      have h := hh ⟨T.index a, p⟩ b (by rw [literal_index ha]; exact hb) hR
      simpa only [Term.subst_rename] using h
  · rintro ⟨F, hF⟩
    let σ : Nat → Term Symbol := fun v =>
      match unslot v with
      | some (i, y) => if h : i < T.addresses.length then F T.addresses[i] y else F [] 0
      | none => F [] 0
    have hσ : ∀ {a}, a ∈ T.addresses → ∀ y, σ (slot (T.index a) y) = F a y := by
      intro a ha y
      simp only [σ, unslot_slot, dite_eq_left (index_lt ha), getElem_index ha]
    have hsub : ∀ {a}, a ∈ T.addresses → ∀ s : Term Symbol,
        (s.rename (slot (T.index a))).subst σ = s.subst (F a) := by
      intro a ha s
      rw [Term.subst_rename]
      exact congrArg s.subst (funext (hσ ha))
    refine ⟨σ, ?_, ?_, ?_⟩
    · rw [Interaction.solves_equations_iff]
      intro l hl s s' hs hs'
      obtain ⟨x, t, hw, rfl⟩ := mem_links.mp hl
      obtain ⟨b, hb, rfl⟩ := Interaction.argument_eq_some.mp hs
      obtain ⟨b', hb', rfl⟩ := Interaction.argument_eq_some.mp hs'
      rw [literal_index (hT.tail hw)] at hb
      rw [literal_index hw] at hb'
      rw [hsub (hT.tail hw), hsub hw]
      exact hF.links hw hb hb'
    · intro v z
      simp only [σ]
      split
      · split
        · exact hF.ground _ _ z
        · exact hF.ground _ _ z
      · exact hF.ground _ _ z
    · intro o b ho hR
      obtain ⟨a, ha, e, hb⟩ := exists_of_literal_eq_some hT ho
      rw [e]
      change height ((b.arg.rename (slot (T.index a))).subst σ) ≤ d
      rw [hsub ha]
      exact hF.heights ha hb hR

end AddressTree

/-- An address other than the root is not its parent. -/
theorem tail_ne_self {α : Type w} {a : List α} (ha : a ≠ []) : a.tail ≠ a := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil ha
  intro h
  have := congrArg List.length h
  simp at this

end Matchings
end Contraction
