import TranscendentalSyntaxMathlib.Width.AddressTrees

/-!
# Cutting and joining address trees

The two operations on trees behind the summaries of the proof of Proposition 7.5(2) (RES-075) of
Paper IV (Resources), Section 7.2 ("Small witnesses") and Appendix A.6, where the summary of a tree
is computed from the summaries of its parts.

* **Pruning, and cutting at a child of the root** (`AddressTree.prune`, `AddressTree.remove`,
  `AddressTree.subtree`): the tree without the addresses that end with `c`; at `c = [y]`, the
  addresses of a tree that do not lie below the child `[y]` of its root; and the subtree below
  `[y]`, with `[y]` as its root. When the tree is well formed and its links join partners, so are
  the parts, for pruning when `c` is not empty (`AddressTree.WellFormed.prune`,
  `AddressTree.WellFormed.remove`, `AddressTree.WellFormed.subtree`, `AddressTree.Partners.prune`,
  `AddressTree.Partners.remove`, `AddressTree.Partners.subtree`), and the two parts at `[y]` have
  fewer addresses (`AddressTree.length_remove_lt`, `AddressTree.length_subtree_lt`). Families
  within a height of the two parts that solve the equation of the link of `[y]` glue into a family
  of the tree (`AddressTree.FamilyWithin.glue`).
* **Step trees and attaching** (`AddressTree.IsStepTree`, `AddressTree.attach`): in a step tree,
  each step is the position, in the parent, of the link of the child it leads to. Attaching a step
  tree `T'` to the root of a step tree `T`, by a link from the position `r` of the root of `T` to
  the position `r'` of the root of `T'`, gives a well-formed step tree whose links join partners
  (`AddressTree.WellFormed.attach`, `AddressTree.Partners.attach`), when `r` is free in `T` and
  `r'` in `T'`. Its families restrict to families of `T` and of `T'` that solve the equation of the
  new link (`AddressTree.FamilyWithin.of_attach_left`, `AddressTree.FamilyWithin.of_attach_right`,
  `AddressTree.FamilyWithin.attach_link`).

Uses, from the core: `Term.subst`. From this package: `Width/AddressTrees.lean` (`AddressTree`,
`AddressTree.WellFormed`, `AddressTree.WellFormed.root_mem`, `AddressTree.Partners`,
`AddressTree.FamilyWithin`) and `Width/RouteFlows.lean` (`literalAt`). From Lean's library:
`List.singleton_suffix_iff_getLast?_eq_some`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v w

namespace AddressTree

variable {ι : Type u} {Symbol : Type v}

/-! ## Addresses below a child of the root -/

section Cut

variable {α : Type w} [DecidableEq α] {T : AddressTree ι α}

omit [DecidableEq α] in
/-- An address whose first step from the root is `y` lies below the child `[y]` of the root. -/
theorem WellFormed.singleton_mem (hT : T.WellFormed) :
    ∀ {a : List α} {y : α}, a ∈ T.addresses → a.getLast? = some y → [y] ∈ T.addresses
  | [], _, _, h => by simp at h
  | [x], _, ha, h => by
    rw [List.getLast?_singleton, Option.some.injEq] at h
    exact h ▸ ha
  | _ :: _ :: _, _, ha, h => by
    rw [List.getLast?_cons_cons] at h
    exact hT.singleton_mem (hT.tail ha) h

omit [DecidableEq α] in
/-- A tree with an address other than the root has a child of the root. -/
theorem WellFormed.exists_singleton (hT : T.WellFormed) {a : List α} (ha : a ∈ T.addresses)
    (hne : a ≠ []) : ∃ y, [y] ∈ T.addresses := by
  cases h : a.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
  | some y => exact ⟨y, hT.singleton_mem ha h⟩

omit [DecidableEq α] in
private theorem getLast?_ne_of_cons {x y : α} {t : List α} (h : (x :: t).getLast? ≠ some y) :
    t.getLast? ≠ some y := fun h' => h (by rw [List.getLast?_cons, h']; rfl)

omit [DecidableEq α] in
private theorem append_singleton_ne {a : List α} {y : α} (h : a ≠ []) : a ++ [y] ≠ [y] := by
  cases a with
  | nil => exact absurd rfl h
  | cons x t => simp

/-- **The tree without the addresses that end with `c`**, the subtree at `c`. -/
def prune (T : AddressTree ι α) (c : List α) : AddressTree ι α :=
  { T with addresses := T.addresses.filter fun a => ¬ c <:+ a }

theorem mem_prune {c a : List α} :
    a ∈ (T.prune c).addresses ↔ a ∈ T.addresses ∧ ¬ c <:+ a := by
  simp [prune]

theorem WellFormed.prune (hT : T.WellFormed) {c : List α} (hc : c ≠ []) :
    (T.prune c).WellFormed where
  nodup := hT.nodup.filter _
  head := by
    obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.mp hT.head
    have h : ¬ c <:+ ([] : List α) := fun h => hc (List.suffix_nil.mp h)
    simp [AddressTree.prune, hys, h]
  tail h := mem_prune.mpr ⟨hT.tail (mem_prune.mp h).1,
    fun hs => (mem_prune.mp h).2 (hs.trans (List.suffix_cons _ _))⟩
  siblings h h' e := hT.siblings (mem_prune.mp h).1 (mem_prune.mp h').1 e
  apart h := hT.apart (mem_prune.mp h).1

theorem Partners.prune {P : ι → Clause Symbol} {R : Symbol → Prop} (hp : T.Partners P R)
    (c : List α) : (T.prune c).Partners P R := fun h => hp (mem_prune.mp h).1

/-- **The tree without the addresses below the child `[y]` of its root**: the tree pruned at
`[y]`, as the addresses below `[y]` are those that end with `y`. -/
def remove (T : AddressTree ι α) (y : α) : AddressTree ι α :=
  T.prune [y]

theorem mem_remove {y : α} {a : List α} :
    a ∈ (T.remove y).addresses ↔ a ∈ T.addresses ∧ a.getLast? ≠ some y := by
  simp only [remove, mem_prune, List.singleton_suffix_iff_getLast?_eq_some, ne_eq]

theorem WellFormed.remove (hT : T.WellFormed) (y : α) : (T.remove y).WellFormed :=
  hT.prune (List.cons_ne_nil y [])

theorem Partners.remove {P : ι → Clause Symbol} {R : Symbol → Prop} (hp : T.Partners P R)
    (y : α) : (T.remove y).Partners P R :=
  hp.prune [y]

theorem length_remove_lt {y : α} (hy : [y] ∈ T.addresses) :
    (T.remove y).addresses.length < T.addresses.length :=
  List.length_filter_lt_length_iff_exists.mpr ⟨[y], hy, by simp⟩

/-- **The subtree below the child `[y]` of the root**, with `[y]` as its root: its address `a` is
the address `a ++ [y]` of the tree. -/
def subtree (T : AddressTree ι α) (y : α) : AddressTree ι α where
  addresses := [] :: (((T.addresses.filter fun a => a.getLast? = some y).filter
    fun a => a ≠ [y]).map List.dropLast)
  label a := T.label (a ++ [y])
  down a := T.down (a ++ [y])
  up a := T.up (a ++ [y])

theorem mem_subtree {y : α} {a : List α} :
    a ∈ (T.subtree y).addresses ↔ a = [] ∨ a ≠ [] ∧ a ++ [y] ∈ T.addresses := by
  simp only [subtree, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨b, ⟨⟨hb, hl⟩, hne⟩, rfl⟩)
    · exact Or.inl rfl
    · obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
      rw [List.dropLast_concat]
      exact Or.inr ⟨fun e => hne (by subst e; rfl), hb⟩
  · rintro (rfl | ⟨hne, ha⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨a ++ [y], ⟨⟨ha, List.getLast?_concat⟩, append_singleton_ne hne⟩,
        List.dropLast_concat⟩

theorem WellFormed.subtree (hT : T.WellFormed) (y : α) : (T.subtree y).WellFormed where
  nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
    · obtain ⟨b, hb, e⟩ := List.mem_map.mp h
      simp only [List.mem_filter, decide_eq_true_eq] at hb
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hb.1.2
      rw [List.dropLast_concat] at e
      subst e
      exact hb.2 rfl
    · refine List.Nodup.map_on (fun b hb b' hb' e => ?_) ((hT.nodup.filter _).filter _)
      simp only [List.mem_filter, decide_eq_true_eq] at hb hb'
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hb.1.2
      obtain ⟨ys', rfl⟩ := List.getLast?_eq_some_iff.mp hb'.1.2
      rw [List.dropLast_concat, List.dropLast_concat] at e
      rw [e]
  head := rfl
  tail {x t} h := by
    obtain ⟨-, hw⟩ := (mem_subtree.mp h).resolve_left (List.cons_ne_nil x t)
    have ht : t ++ [y] ∈ T.addresses := hT.tail (x := x) hw
    by_cases h0 : t = []
    · exact mem_subtree.mpr (Or.inl h0)
    · exact mem_subtree.mpr (Or.inr ⟨h0, ht⟩)
  siblings {x x' t} h h' e := by
    obtain ⟨-, hw⟩ := (mem_subtree.mp h).resolve_left (List.cons_ne_nil x t)
    obtain ⟨-, hw'⟩ := (mem_subtree.mp h').resolve_left (List.cons_ne_nil x' t)
    exact hT.siblings (t := t ++ [y]) hw hw' e
  apart {x z t} h := by
    obtain ⟨-, hw⟩ := (mem_subtree.mp h).resolve_left (List.cons_ne_nil x (z :: t))
    exact hT.apart (t := t ++ [y]) hw

theorem Partners.subtree {P : ι → Clause Symbol} {R : Symbol → Prop} (hp : T.Partners P R)
    (y : α) : (T.subtree y).Partners P R := fun {x t} h =>
  hp (t := t ++ [y]) ((mem_subtree.mp h).resolve_left (List.cons_ne_nil x t)).2

theorem length_subtree_lt (hT : T.WellFormed) {y : α} (hy : [y] ∈ T.addresses) :
    (T.subtree y).addresses.length < T.addresses.length := by
  have h₁ : ((T.addresses.filter fun a => a.getLast? = some y).filter fun a => a ≠ [y]).length
      < (T.addresses.filter fun a => a.getLast? = some y).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨[y], by simp [hy], by simp⟩
  have h₂ : (T.addresses.filter fun a => a.getLast? = some y).length < T.addresses.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨[], hT.root_mem, by simp⟩
  simp only [subtree, List.length_cons, List.length_map]
  omega

/-- The family glued from a family `F₀` of the tree without the addresses below `[y]` and a family
`F₁` of the subtree below `[y]`. -/
def glueFamily (y : α) (F₀ F₁ : List α → Nat → Term Symbol) (a : List α) : Nat → Term Symbol :=
  if a.getLast? = some y then F₁ a.dropLast else F₀ a

theorem glueFamily_of_ne {y : α} {F₀ F₁ : List α → Nat → Term Symbol} {a : List α}
    (h : a.getLast? ≠ some y) : glueFamily y F₀ F₁ a = F₀ a :=
  ite_eq_right h

theorem glueFamily_nil {y : α} {F₀ F₁ : List α → Nat → Term Symbol} :
    glueFamily y F₀ F₁ [] = F₀ [] :=
  glueFamily_of_ne (by simp)

theorem glueFamily_append {y : α} {F₀ F₁ : List α → Nat → Term Symbol} (a : List α) :
    glueFamily y F₀ F₁ (a ++ [y]) = F₁ a := by
  rw [glueFamily, ite_eq_left List.getLast?_concat, List.dropLast_concat]

theorem glueFamily_singleton {y : α} {F₀ F₁ : List α → Nat → Term Symbol} :
    glueFamily y F₀ F₁ [y] = F₁ [] :=
  glueFamily_append []

/-- **Families of the two parts glue into a family of the tree**, when they solve the equation of
the link of `[y]`. -/
theorem FamilyWithin.glue {P : ι → Clause Symbol} {R : Symbol → Prop} {d : Nat} {y : α}
    {F₀ F₁ : List α → Nat → Term Symbol} (h₀ : FamilyWithin P R (T.remove y) d F₀)
    (h₁ : FamilyWithin P R (T.subtree y) d F₁)
    (hl : ∀ {b b' : Literal Symbol}, literalAt P (T.label []) (T.down [y]) = some b →
      literalAt P (T.label [y]) (T.up [y]) = some b' →
        b.arg.subst (F₀ []) = b'.arg.subst (F₁ [])) :
    FamilyWithin P R T d (glueFamily y F₀ F₁) where
  ground a x z := by
    unfold glueFamily
    split
    · exact h₁.ground _ _ _
    · exact h₀.ground _ _ _
  links := by
    intro x t hw b b' hb hb'
    by_cases hx : (x :: t).getLast? = some y
    · obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hx
      cases ys with
      | nil =>
        have e : x = y ∧ t = [] := by simpa using hys
        obtain ⟨hxy, rfl⟩ := e
        rw [hxy] at hb hb'
        rw [hxy, glueFamily_nil, glueFamily_singleton]
        exact hl hb hb'
      | cons w ys =>
        have e : x = w ∧ t = ys ++ [y] := by simpa using hys
        obtain ⟨-, rfl⟩ := e
        have hm : x :: ys ∈ (T.subtree y).addresses :=
          mem_subtree.mpr (Or.inr ⟨List.cons_ne_nil x ys, hw⟩)
        rw [show x :: (ys ++ [y]) = (x :: ys) ++ [y] from rfl, glueFamily_append,
          glueFamily_append]
        exact h₁.links hm hb hb'
    · rw [glueFamily_of_ne hx, glueFamily_of_ne (getLast?_ne_of_cons hx)]
      exact h₀.links (mem_remove.mpr ⟨hw, hx⟩) hb hb'
  heights := by
    intro a ha p b hb hR
    by_cases h : a.getLast? = some y
    · obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
      rw [glueFamily_append]
      have hm : ys ∈ (T.subtree y).addresses := by
        by_cases h0 : ys = []
        · exact mem_subtree.mpr (Or.inl h0)
        · exact mem_subtree.mpr (Or.inr ⟨h0, ha⟩)
      exact h₁.heights hm hb hR
    · rw [glueFamily_of_ne h]
      exact h₀.heights (mem_remove.mpr ⟨ha, h⟩) hb hR

end Cut

/-! ## Step trees and attaching -/

section Attach

/-- **A step tree**: each step is the position, in the parent, of the link of the child it leads
to, so that two children of one address are told apart by their steps. -/
def IsStepTree (T : AddressTree ι Nat) : Prop :=
  ∀ {x : Nat} {t : List Nat}, x :: t ∈ T.addresses → T.down (x :: t) = x

/-- **The tree of one address**, the root, of index `j`. -/
def single (j : ι) : AddressTree ι Nat where
  addresses := [[]]
  label _ := j
  down a := a.headD 0
  up _ := 0

theorem single_wellFormed (j : ι) : (single j).WellFormed where
  nodup := List.nodup_singleton _
  head := rfl
  tail h := by simp [single] at h
  siblings h := by simp [single] at h
  apart h := by simp [single] at h

theorem single_partners (P : ι → Clause Symbol) (R : Symbol → Prop) (j : ι) :
    (single j).Partners P R := fun h => by simp [single] at h

theorem single_isStepTree (j : ι) : (single j).IsStepTree := fun h => by simp [single] at h

/-- **`T'` attached to the root of `T`**, by a link from the position `r` of the root of `T`, the
step of the new child, to the position `r'` of the root of `T'`: the address `a` of `T'` is the
address `a ++ [r]`. -/
def attach (T T' : AddressTree ι Nat) (r r' : Nat) : AddressTree ι Nat where
  addresses := T.addresses ++ T'.addresses.map (· ++ [r])
  label a := if a.getLast? = some r then T'.label a.dropLast else T.label a
  down a := a.headD 0
  up a := if a = [r] then r' else if a.getLast? = some r then T'.up a.dropLast else T.up a

variable {T T' : AddressTree ι Nat} {r r' : Nat}

theorem mem_attach {a : List Nat} :
    a ∈ (T.attach T' r r').addresses ↔ a ∈ T.addresses ∨ ∃ c ∈ T'.addresses, a = c ++ [r] := by
  simp only [attach, List.mem_append, List.mem_map]
  exact or_congr Iff.rfl ⟨fun ⟨c, hc, e⟩ => ⟨c, hc, e.symm⟩, fun ⟨c, hc, e⟩ => ⟨c, hc, e.symm⟩⟩

theorem attach_label_of_ne {a : List Nat} (h : a.getLast? ≠ some r) :
    (T.attach T' r r').label a = T.label a :=
  ite_eq_right h

theorem attach_label_nil : (T.attach T' r r').label [] = T.label [] :=
  attach_label_of_ne (by simp)

theorem attach_label_append (a : List Nat) : (T.attach T' r r').label (a ++ [r]) = T'.label a := by
  simp [attach]

theorem attach_label_singleton : (T.attach T' r r').label [r] = T'.label [] :=
  attach_label_append []

theorem attach_up_singleton : (T.attach T' r r').up [r] = r' :=
  ite_eq_left rfl

theorem attach_up_append {a : List Nat} (h : a ≠ []) :
    (T.attach T' r r').up (a ++ [r]) = T'.up a := by
  simp [attach, append_singleton_ne h]

theorem attach_up_of_ne {a : List Nat} (h : a.getLast? ≠ some r) :
    (T.attach T' r r').up a = T.up a := by
  have h' : a ≠ [r] := fun e => h (by rw [e]; rfl)
  simp only [attach, ite_eq_right h', ite_eq_right h]

theorem getLast?_ne_of_not_mem (hT : T.WellFormed) (hr : [r] ∉ T.addresses) {a : List Nat}
    (ha : a ∈ T.addresses) : a.getLast? ≠ some r :=
  fun h => hr (hT.singleton_mem ha h)

theorem isStepTree_attach : (T.attach T' r r').IsStepTree := fun _ => rfl

/-- The children of the root of `T'` attached to `T` are those of `T`, and the new child. -/
theorem singleton_mem_attach {x : Nat} (h : [x] ∈ (T.attach T' r r').addresses) :
    [x] ∈ T.addresses ∨ x = r := by
  rcases mem_attach.mp h with h | ⟨c, -, e⟩
  · exact Or.inl h
  · cases c with
    | nil => exact Or.inr (by simpa using e)
    | cons w c => simp at e

/-- **Attaching keeps trees well formed**, when the step `r` is free at the root of `T` and the
position `r'` is free at the root of `T'`. -/
theorem WellFormed.attach (hT : T.WellFormed) (hT' : T'.WellFormed) (hs : T.IsStepTree)
    (hs' : T'.IsStepTree) (hr : [r] ∉ T.addresses) (hr' : ∀ {x}, [x] ∈ T'.addresses → x ≠ r') :
    (T.attach T' r r').WellFormed where
  nodup := by
    refine List.nodup_append.mpr ⟨hT.nodup, hT'.nodup.map fun a b e => List.append_cancel_right e,
      ?_⟩
    intro a ha b hb e
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hb
    exact getLast?_ne_of_not_mem hT hr ha (by rw [e]; exact List.getLast?_concat)
  head := by
    change (T.addresses ++ _).head? = some []
    rw [List.head?_append, hT.head]
    rfl
  tail {x t} h := by
    rcases mem_attach.mp h with h | ⟨c, hc, e⟩
    · exact mem_attach.mpr (Or.inl (hT.tail h))
    · cases c with
      | nil =>
        have e' : x = r ∧ t = [] := by simpa using e
        rw [e'.2]
        exact mem_attach.mpr (Or.inl hT.root_mem)
      | cons w c =>
        have e' : x = w ∧ t = c ++ [r] := by simpa using e
        exact mem_attach.mpr (Or.inr ⟨c, hT'.tail hc, e'.2⟩)
  siblings _ _ e := e
  apart {x z t} h := by
    change x ≠ (T.attach T' r r').up (z :: t)
    rcases mem_attach.mp h with h | ⟨c, hc, e⟩
    · rw [attach_up_of_ne (getLast?_ne_of_not_mem hT hr (hT.tail h))]
      have := hT.apart h
      rw [hs h] at this
      exact this
    · cases c with
      | nil => simp at e
      | cons w c =>
        cases c with
        | nil =>
          have e' : x = w ∧ z = r ∧ t = [] := by simpa using e
          obtain ⟨hxw, hzr, rfl⟩ := e'
          rw [hzr, attach_up_singleton, hxw]
          exact hr' hc
        | cons w' c =>
          have e' : x = w ∧ z = w' ∧ t = c ++ [r] := by simpa using e
          obtain ⟨hxw, hzw, rfl⟩ := e'
          rw [hxw, hzw, show w' :: (c ++ [r]) = (w' :: c) ++ [r] from rfl,
            attach_up_append (List.cons_ne_nil w' c)]
          have := hT'.apart hc
          rw [hs' hc] at this
          exact this

/-- **Attaching keeps the links between partners**, when the new link joins partners. -/
theorem Partners.attach {P : ι → Clause Symbol} {R : Symbol → Prop} (hT : T.WellFormed)
    (hs : T.IsStepTree) (hs' : T'.IsStepTree) (hr : [r] ∉ T.addresses) (hp : T.Partners P R)
    (hp' : T'.Partners P R)
    (hl : ∃ a b, literalAt P (T.label []) r = some a ∧ literalAt P (T'.label []) r' = some b ∧
      R a.symbol ∧ a.Complementary b) :
    (T.attach T' r r').Partners P R := by
  intro x t h
  rcases mem_attach.mp h with h | ⟨c, hc, e⟩
  · rw [attach_label_of_ne (getLast?_ne_of_not_mem hT hr (hT.tail h)),
      attach_label_of_ne (getLast?_ne_of_not_mem hT hr h),
      attach_up_of_ne (getLast?_ne_of_not_mem hT hr h)]
    have := hp h
    rw [hs h] at this
    exact this
  · cases c with
    | nil =>
      have e' : x = r ∧ t = [] := by simpa using e
      obtain ⟨hx, rfl⟩ := e'
      rw [hx, attach_label_nil, attach_label_singleton, attach_up_singleton]
      exact hl
    | cons w c =>
      have e' : x = w ∧ t = c ++ [r] := by simpa using e
      obtain ⟨hx, rfl⟩ := e'
      rw [hx, show w :: (c ++ [r]) = (w :: c) ++ [r] from rfl, attach_label_append,
        attach_label_append, attach_up_append (List.cons_ne_nil w c)]
      have := hp' hc
      rw [hs' hc] at this
      exact this

/-- **A family of the attached tree restricts to a family of `T`.** -/
theorem FamilyWithin.of_attach_left {P : ι → Clause Symbol} {R : Symbol → Prop} {d : Nat}
    {F : List Nat → Nat → Term Symbol} (hT : T.WellFormed) (hs : T.IsStepTree)
    (hr : [r] ∉ T.addresses) (h : FamilyWithin P R (T.attach T' r r') d F) :
    FamilyWithin P R T d F where
  ground := h.ground
  links {x t} hw {b b'} hb hb' := by
    have ht := getLast?_ne_of_not_mem hT hr (hT.tail hw)
    have hxt := getLast?_ne_of_not_mem hT hr hw
    rw [hs hw] at hb
    refine h.links (mem_attach.mpr (Or.inl hw)) ?_ ?_
    · rw [attach_label_of_ne ht]
      exact hb
    · rw [attach_label_of_ne hxt, attach_up_of_ne hxt]
      exact hb'
  heights {a} ha {p b} hb hR :=
    h.heights (mem_attach.mpr (Or.inl ha))
      (by rw [attach_label_of_ne (getLast?_ne_of_not_mem hT hr ha)]; exact hb) hR

/-- **A family of the attached tree restricts to a family of `T'`**, read at the addresses
`a ++ [r]`. -/
theorem FamilyWithin.of_attach_right {P : ι → Clause Symbol} {R : Symbol → Prop} {d : Nat}
    {F : List Nat → Nat → Term Symbol} (hs' : T'.IsStepTree)
    (h : FamilyWithin P R (T.attach T' r r') d F) :
    FamilyWithin P R T' d (fun a => F (a ++ [r])) where
  ground a := h.ground (a ++ [r])
  links {x t} hw {b b'} hb hb' := by
    rw [hs' hw] at hb
    refine h.links (x := x) (t := t ++ [r]) (mem_attach.mpr (Or.inr ⟨x :: t, hw, rfl⟩)) ?_ ?_
    · rw [attach_label_append]
      exact hb
    · rw [show x :: (t ++ [r]) = (x :: t) ++ [r] from rfl, attach_label_append,
        attach_up_append (List.cons_ne_nil x t)]
      exact hb'
  heights {a} ha {p b} hb hR :=
    h.heights (mem_attach.mpr (Or.inr ⟨a, ha, rfl⟩)) (by rw [attach_label_append]; exact hb) hR

/-- **A family of the attached tree solves the equation of the new link.** -/
theorem FamilyWithin.attach_link {P : ι → Clause Symbol} {R : Symbol → Prop} {d : Nat}
    {F : List Nat → Nat → Term Symbol} (hT' : T'.WellFormed)
    (h : FamilyWithin P R (T.attach T' r r') d F) {b b' : Literal Symbol}
    (hb : literalAt P (T.label []) r = some b) (hb' : literalAt P (T'.label []) r' = some b') :
    b.arg.subst (F []) = b'.arg.subst (F [r]) := by
  refine h.links (x := r) (t := []) (mem_attach.mpr (Or.inr ⟨[], hT'.root_mem, rfl⟩)) ?_ ?_
  · rw [attach_label_nil]
    exact hb
  · rw [attach_label_singleton, attach_up_singleton]
    exact hb'

end Attach

end AddressTree

end Matchings
end Contraction
