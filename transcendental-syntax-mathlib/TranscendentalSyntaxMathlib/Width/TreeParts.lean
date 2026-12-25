import TranscendentalSyntax.Interactions.Connectivity
import TranscendentalSyntaxMathlib.Unification.CutHeights
import TranscendentalSyntaxMathlib.Width.TreeGluing

/-!
# Parts of address trees

The proof of Proposition 7.17 "Cycle rank one" (RES-120) of Paper IV (Resources), Section 7.8
("Reductions") and Appendix A.6 ("Cycle rank one"), solves a tree matching part by part: the
subtree of an instance from the subtrees of its children, and the subtree of an instance `γ`
from the subtree of a descendant `γ'` with the same key and the *context* between them, whose
*closing* is a connected matching of cycle rank `1`. This module gives these parts on the
address trees of `Width/AddressTrees.lean`, whose addresses list their steps with the last step
first, so that the subtree at the address `g` holds the addresses that end with `g`.

* **Subtrees at any address, pruning** (`AddressTree.below`, `AddressTree.prune`): the subtree at
  `g`, rooted at `g`, whose address `c` is the address `c ++ g` of the tree (`mem_below`,
  `below_label`), obtained by taking the subtree below a child of the root once for each step of
  `g`; and the tree without the addresses that end with `c`. Both keep trees well formed and
  links between partners.
* **Closings** (`AddressTree.closeWith`): the interaction of a well-formed tree with one more link
  is connected and of cycle rank `1` (`WellFormed.connected_closeWith`,
  `WellFormed.cycleRank_closeWith`, from `WellFormed.length_links`: a tree has one link fewer than
  addresses), and a matching when the new link joins two partners at two different occurrences
  that lie on no link (`WellFormed.isMatching_closeWith`). Its ground unifiers are ground unifiers
  of the tree (`hasGroundUnifier_of_closeWith`).
* **Contexts** (`AddressTree.context`, `AddressTree.closing`): for an address `g` other than the
  root and a descendant `x' :: (c₀ ++ g)` at the key of `g` (the same index and the same position
  of the link to the parent), the subtree at `g` pruned at that descendant, and its closing by the
  link from the occurrence of the parent `c₀` at the position of its link to the descendant to the
  occurrence of the root `g` at its key: a connected matching of cycle rank `1`
  (`isMatching_closing`, `connected_closing`, `cycleRank_closing`). The paper's top occurrence is
  that of `g`, its bottom occurrence that of `c₀`. A family of the context reads on the addresses
  of the tree (`FamilyWithin.solvedOn_context`).
* **Families on sets of addresses** (`AddressTree.SolvesLink`, `AddressTree.SolvedOn`): a family
  of substitutions, one for each address, solves the link of an address to its parent when it
  unifies the two arguments; on a set `S` of addresses it is *within height `e`* when it solves
  the links between addresses of `S` and gives the arguments on `R` of the addresses of `S` height
  at most `e`. Families agree with substitutions of the variables of the whole tree, the variable
  `y` of the address `a` being `slot (T.index a) y` (`globalOf`, `familyOf`, `subst_globalOf`,
  `subst_familyOf`), and the links of a list of addresses give a system of equations
  (`equationsAt`) that a substitution solves exactly when its family solves their links
  (`solves_equationsAt_iff`, `solves_globalOf_iff`). Every such system is solvable under (H)
  (`solvable_equationsAt`).
* **Splitting** (`mem_inside_subtree_iff`, `mem_inside_context_iff`): the links inside the subtree
  at `g` are those inside the strict descendants of `g` and those of its children, and, for a
  descendant `g'` of `g`, those inside the context, those inside the subtree at `g'` and the link
  of `g'`. **Gluing** (`solvedOn_below_of_children`): families within `e` of the subtrees of the
  children of `g` glue into one of the strict descendants of `g`, each address being read in the
  family of the child of `g` above it (`childAbove`).
* **Ground families** (`SolvedOn.exists_familyWithin`): a family within `d` on all addresses gives
  a family within `d` of ground substitutions, through a principal unifier and a symbol `z`.

Uses, from the core: `Interaction` with `instances`, `links`, `endpoints`, `literal`, `argument`,
`equations`, `Reaches`, `Interaction.mem_endpoints`, `Interaction.argument_eq_some`,
`Interaction.solves_equations_iff`, `Interaction.Reaches.mono`; `slot`, `slot_inj`, `unslot_slot`;
`Term.rename`, `Term.subst_rename`, `Term.subst_comp`, `Term.subst_id`, `Term.Absent`,
`Term.absent_subst_var`; `FiniteUnification.Solves`, `Solves.compose`, `Principal`,
`Principal.var_of_unused`, `Unused`; `ProtectedFork.height`. From this package:
`Unification/CutHeights.lean` (`exists_principal_of_solvable`, `Principal.height_subst_le`),
`Unification/UnifierHeight.lean` (`height_subst_symbol`, `absent_subst_symbol`),
`Width/TreeGluing.lean` (`AddressTree.subtree`, `mem_subtree`, `WellFormed.subtree`,
`Partners.subtree`), `Width/AddressTrees.lean` (`AddressTree`, `index`, `linkOf`,
`toInteraction`, `WellFormed`, `Partners`, `FamilyWithin`, `index_lt`, `index_inj`,
`getElem_index`, `literal_index`, `mem_links`, `linkOf_mem`, `WellFormed.root_mem`,
`WellFormed.index_root`, `WellFormed.endpoints_nodup`, `WellFormed.isMatching`,
`WellFormed.connected`, `WellFormed.hasGroundUnifier_iff`), `Width/Cells.lean`
(`HasGroundUnifier`), `Width/RouteFlows.lean` (`literalAt`) and `Width/Matchings.lean`
(`IsMatching`, `Connected`, `cycleRank`, `SatisfiesH`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork FiniteUnification

universe u v w

namespace AddressTree

variable {ι : Type u} {Symbol : Type v} {α : Type w} [DecidableEq α]

/-! ## Subtrees at any address -/

section Below

/-- **The subtree at the address `g`**, rooted at `g`: its address `c` is the address `c ++ g` of
the tree. It is the subtree below a child of the root (`AddressTree.subtree`), taken once for each
step of `g`, from the root down. -/
def below (T : AddressTree ι α) : List α → AddressTree ι α
  | [] => T
  | x :: g => (T.below g).subtree x

variable {T : AddressTree ι α}

theorem below_label : ∀ (g c : List α), (T.below g).label c = T.label (c ++ g)
  | [], c => by simp [below]
  | x :: g, c => by
    change (T.below g).label (c ++ [x]) = _
    rw [below_label g (c ++ [x])]
    simp

theorem below_down : ∀ (g c : List α), (T.below g).down c = T.down (c ++ g)
  | [], c => by simp [below]
  | x :: g, c => by
    change (T.below g).down (c ++ [x]) = _
    rw [below_down g (c ++ [x])]
    simp

theorem below_up : ∀ (g c : List α), (T.below g).up c = T.up (c ++ g)
  | [], c => by simp [below]
  | x :: g, c => by
    change (T.below g).up (c ++ [x]) = _
    rw [below_up g (c ++ [x])]
    simp

theorem WellFormed.below (hT : T.WellFormed) : ∀ g : List α, (T.below g).WellFormed
  | [] => hT
  | x :: g => (hT.below g).subtree x

theorem Partners.below {P : ι → Clause Symbol} {R : Symbol → Prop} (hp : T.Partners P R) :
    ∀ g : List α, (T.below g).Partners P R
  | [] => hp
  | x :: g => Partners.subtree (T := T.below g) (Partners.below hp g) x

/-- The addresses of the subtree at an address `g` of a well-formed tree are the `c` such that
`c ++ g` is an address of the tree. -/
theorem mem_below (hT : T.WellFormed) :
    ∀ {g : List α}, g ∈ T.addresses → ∀ {c : List α},
      c ∈ (T.below g).addresses ↔ c ++ g ∈ T.addresses
  | [], _, c => by simp [below]
  | x :: g, hg, c => by
    change c ∈ ((T.below g).subtree x).addresses ↔ _
    rw [mem_subtree, mem_below hT (hT.tail hg)]
    constructor
    · rintro (rfl | ⟨-, h⟩)
      · exact hg
      · simpa using h
    · intro h
      by_cases hc : c = []
      · exact Or.inl hc
      · exact Or.inr ⟨hc, by simpa using h⟩

omit [DecidableEq α] in
/-- In a well-formed tree, every suffix of an address is an address. -/
theorem WellFormed.suffix_mem (hT : T.WellFormed) :
    ∀ {a : List α}, a ∈ T.addresses → ∀ {s : List α}, s <:+ a → s ∈ T.addresses
  | [], ha, s, hs => by
    rw [List.suffix_nil.mp hs]
    exact ha
  | _ :: _, ha, _, hs => by
    rcases List.suffix_cons_iff.mp hs with rfl | hs'
    · exact ha
    · exact hT.suffix_mem (hT.tail ha) hs'

end Below

/-! ## Pruning -/

section Prune

/-- **The tree without the addresses that end with `c`**, the subtree at `c`. -/
def prune (T : AddressTree ι α) (c : List α) : AddressTree ι α :=
  { T with addresses := T.addresses.filter fun a => ¬ c <:+ a }

variable {T : AddressTree ι α}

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

end Prune

/-! ## Closings -/

section Closing

/-- **The interaction of `T` with one more link `l`**: the closing of a context, when `l` joins its
top and bottom occurrences. -/
def closeWith (T : AddressTree ι α) (l : Link) : TranscendentalSyntax.Interaction ι :=
  ⟨T.toInteraction.instances, T.toInteraction.links ++ [l]⟩

variable {T : AddressTree ι α}

/-- The occurrences on the links of an address tree: those of each address other than the root,
and of its parent, at the positions of their link. -/
theorem mem_endpoints {o : Occurrence} : o ∈ T.toInteraction.endpoints ↔ ∃ x t,
    x :: t ∈ T.addresses ∧
      (o = ⟨T.index t, T.down (x :: t)⟩ ∨ o = ⟨T.index (x :: t), T.up (x :: t)⟩) := by
  rw [Interaction.mem_endpoints]
  constructor
  · rintro ⟨l, hl, ho⟩
    obtain ⟨x, t, hw, rfl⟩ := mem_links.mp hl
    exact ⟨x, t, hw, ho⟩
  · rintro ⟨x, t, hw, ho⟩
    exact ⟨_, linkOf_mem hw, ho⟩

/-- **A tree has one link fewer than addresses.** -/
theorem WellFormed.length_links (hT : T.WellFormed) :
    T.toInteraction.links.length + 1 = T.addresses.length := by
  obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.mp hT.head
  have hnd := hT.nodup
  rw [hys] at hnd
  have hne : ∀ a ∈ ys, a ≠ [] := fun a ha e => (List.nodup_cons.mp hnd).1 (e ▸ ha)
  have key : ∀ zs : List (List α), (∀ a ∈ zs, a ≠ []) →
      (zs.filterMap T.linkOf).length = zs.length := by
    intro zs hzs
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      cases z with
      | nil => exact absurd rfl (hzs [] List.mem_cons_self)
      | cons x t =>
        simp only [List.filterMap_cons, linkOf, List.length_cons]
        rw [ih fun a ha => hzs a (List.mem_cons_of_mem _ ha)]
  simp only [toInteraction, hys, List.filterMap_cons, linkOf, List.length_cons]
  rw [key ys hne]

/-- **A tree with one more link has cycle rank `1`.** -/
theorem WellFormed.cycleRank_closeWith (hT : T.WellFormed) (l : Link) :
    cycleRank (T.closeWith l) = 1 := by
  have h := hT.length_links
  simp only [cycleRank, closeWith, List.length_append, List.length_singleton, length_instances]
  omega

/-- **A tree with one more link is connected.** -/
theorem WellFormed.connected_closeWith (hT : T.WellFormed) (l : Link) :
    Connected (T.closeWith l) := by
  obtain ⟨hne, hr⟩ := hT.connected
  exact ⟨hne, fun n hn => (hr n hn).mono fun l' hl' => List.mem_append_left _ hl'⟩

/-- **A tree with one more link is a matching** when the new link joins two partners at two
different occurrences that lie on no link of the tree. -/
theorem WellFormed.isMatching_closeWith {P : ι → Clause Symbol} {R : Symbol → Prop}
    (hT : T.WellFormed) (hp : T.Partners P R) {l : Link}
    (h₁ : l.1 ∉ T.toInteraction.endpoints) (h₂ : l.2 ∉ T.toInteraction.endpoints)
    (h₁₂ : l.1 ≠ l.2)
    (hl : ∃ a b, T.toInteraction.literal P l.1 = some a ∧
      T.toInteraction.literal P l.2 = some b ∧ R a.symbol ∧ a.Complementary b) :
    IsMatching P R (T.closeWith l) where
  partners l' hl' := by
    rcases List.mem_append.mp hl' with h | h
    · exact (hT.isMatching hp).partners l' h
    · rw [List.mem_singleton.mp h]
      exact hl
  disjoint := by
    have e : (T.closeWith l).endpoints = T.toInteraction.endpoints ++ [l.1, l.2] := by
      simp [closeWith, Interaction.endpoints, List.flatMap_append]
    rw [e, List.perm_append_comm.nodup_iff]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨h₂, hT.endpoints_nodup⟩⟩
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact h₁₂ h
    · exact h₁ h

/-- A ground unifier of a tree with one more link is one of the tree. -/
theorem hasGroundUnifier_of_closeWith {P : ι → Clause Symbol} {R : Symbol → Prop} {l : Link}
    {d : Nat} (h : HasGroundUnifier P R (T.closeWith l) d) :
    HasGroundUnifier P R T.toInteraction d := by
  obtain ⟨σ, hσ, hg, hh⟩ := h
  refine ⟨σ, Solves.of_subset (fun q hq => ?_) hσ, hg, hh⟩
  obtain ⟨l', hl', h₁, h₂⟩ := Interaction.mem_equations.mp hq
  exact Interaction.mem_equations.mpr ⟨l', List.mem_append_left _ hl', h₁, h₂⟩

end Closing

/-! ## Families on sets of addresses -/

section Families

variable (P : ι → Clause Symbol) (R : Symbol → Prop) (T : AddressTree ι α)

/-- The family `F` **solves the link** of the address `x :: t` to its parent: it unifies the
arguments at the two positions of the link. -/
def SolvesLink (F : List α → Nat → Term Symbol) (x : α) (t : List α) : Prop :=
  ∀ b b' : Literal Symbol, literalAt P (T.label t) (T.down (x :: t)) = some b →
    literalAt P (T.label (x :: t)) (T.up (x :: t)) = some b' →
      b.arg.subst (F t) = b'.arg.subst (F (x :: t))

/-- **A family within height `e` on a set `S` of addresses**: it solves the link of each address of
`S` whose parent is in `S`, and gives every argument on `R` of every address of `S` height at most
`e`. -/
structure SolvedOn (S : List α → Prop) (e : Nat) (F : List α → Nat → Term Symbol) :
    Prop where
  links : ∀ {x : α} {t : List α}, x :: t ∈ T.addresses → S (x :: t) → S t →
    SolvesLink P T F x t
  heights : ∀ {a : List α}, a ∈ T.addresses → S a → ∀ {p : Nat} {b : Literal Symbol},
    literalAt P (T.label a) p = some b → R b.symbol → height (b.arg.subst (F a)) ≤ e

/-- The equation of the link of an address to its parent, with the variable `y` of the instance
at the address `a` renamed `slot (T.index a) y`, when both ends hold literals. -/
def linkEquation : List α → Option (Equation Symbol)
  | [] => none
  | x :: t => (literalAt P (T.label t) (T.down (x :: t))).bind fun b =>
    (literalAt P (T.label (x :: t)) (T.up (x :: t))).map fun b' =>
      (b.arg.rename (slot (T.index t)), b'.arg.rename (slot (T.index (x :: t))))

/-- The equations of the links of the addresses `as` to their parents. -/
def equationsAt (as : List (List α)) : List (Equation Symbol) :=
  as.filterMap (T.linkEquation P)

open scoped Classical in
/-- The addresses of `S` whose parents are in `S`: the links inside `S`. -/
noncomputable def inside (S : List α → Prop) : List (List α) :=
  T.addresses.filter fun a => S a ∧ S a.tail

/-- The children of the address `g`. -/
def children (g : List α) : List (List α) :=
  T.addresses.filter fun a => a ≠ [] ∧ a.tail = g

/-- The substitution of the variables of the instances of `T` given by a family: the variable `y`
of the instance at the address `a` is `slot (T.index a) y`. -/
def globalOf (F : List α → Nat → Term Symbol) : Nat → Term Symbol := fun v =>
  match unslot v with
  | some (i, y) => if h : i < T.addresses.length then F T.addresses[i] y else .var v
  | none => .var v

/-- The family given by a substitution of the variables of the instances of `T`. -/
def familyOf (θ : Nat → Term Symbol) (a : List α) (y : Nat) : Term Symbol :=
  θ (slot (T.index a) y)

variable {P R T}

omit [DecidableEq α] in
theorem mem_inside {S : List α → Prop} {a : List α} :
    a ∈ T.inside S ↔ a ∈ T.addresses ∧ S a ∧ S a.tail := by
  simp [inside]

theorem mem_children {g a : List α} :
    a ∈ T.children g ↔ a ∈ T.addresses ∧ a ≠ [] ∧ a.tail = g := by
  simp [children]

theorem subst_familyOf (θ : Nat → Term Symbol) (a : List α) (s : Term Symbol) :
    (s.rename (slot (T.index a))).subst θ = s.subst (T.familyOf θ a) :=
  Term.subst_rename _ _ _

theorem familyOf_globalOf {a : List α} (ha : a ∈ T.addresses)
    (F : List α → Nat → Term Symbol) : T.familyOf (T.globalOf F) a = F a := by
  funext y
  simp only [familyOf, globalOf, unslot_slot, dite_eq_left (index_lt ha), getElem_index ha]

theorem subst_globalOf {a : List α} (ha : a ∈ T.addresses) (F : List α → Nat → Term Symbol)
    (s : Term Symbol) : (s.rename (slot (T.index a))).subst (T.globalOf F) = s.subst (F a) := by
  rw [subst_familyOf, familyOf_globalOf ha]

omit [DecidableEq α] in
theorem solvesLink_congr {F F' : List α → Nat → Term Symbol} {x : α} {t : List α}
    (h₁ : F t = F' t) (h₂ : F (x :: t) = F' (x :: t)) :
    T.SolvesLink P F x t ↔ T.SolvesLink P F' x t := by
  unfold SolvesLink
  rw [h₁, h₂]

theorem linkEquation_eq_some {x : α} {t : List α} {q : Equation Symbol} :
    T.linkEquation P (x :: t) = some q ↔ ∃ b b',
      literalAt P (T.label t) (T.down (x :: t)) = some b ∧
      literalAt P (T.label (x :: t)) (T.up (x :: t)) = some b' ∧
      q = (b.arg.rename (slot (T.index t)), b'.arg.rename (slot (T.index (x :: t)))) := by
  simp only [linkEquation, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨b, hb, b', hb', rfl⟩
    exact ⟨b, b', hb, hb', rfl⟩
  · rintro ⟨b, b', hb, hb', rfl⟩
    exact ⟨b, hb, b', hb', rfl⟩

theorem equationsAt_append (as bs : List (List α)) :
    T.equationsAt P (as ++ bs) = T.equationsAt P as ++ T.equationsAt P bs :=
  List.filterMap_append

/-- The equations of a list of addresses depend only on which addresses other than the root it
holds. -/
theorem mem_equationsAt_congr {as bs : List (List α)}
    (h : ∀ x t, x :: t ∈ as ↔ x :: t ∈ bs) (q : Equation Symbol) :
    q ∈ T.equationsAt P as ↔ q ∈ T.equationsAt P bs := by
  simp only [equationsAt, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hq⟩
    cases a with
    | nil => simp [linkEquation] at hq
    | cons x t => exact ⟨x :: t, (h x t).mp ha, hq⟩
  · rintro ⟨a, ha, hq⟩
    cases a with
    | nil => simp [linkEquation] at hq
    | cons x t => exact ⟨x :: t, (h x t).mpr ha, hq⟩

/-- **A substitution solves the equations of the links of `as` exactly when its family solves
these links.** -/
theorem solves_equationsAt_iff {as : List (List α)} {θ : Nat → Term Symbol} :
    Solves (T.equationsAt P as) θ ↔
      ∀ x t, x :: t ∈ as → T.SolvesLink P (T.familyOf θ) x t := by
  constructor
  · intro h x t hw b b' hb hb'
    have hq : (b.arg.rename (slot (T.index t)), b'.arg.rename (slot (T.index (x :: t)))) ∈
        T.equationsAt P as :=
      List.mem_filterMap.mpr ⟨x :: t, hw, linkEquation_eq_some.mpr ⟨b, b', hb, hb', rfl⟩⟩
    have e := h _ hq
    simpa only [subst_familyOf] using e
  · intro h q hq
    obtain ⟨a, ha, hq⟩ := List.mem_filterMap.mp hq
    cases a with
    | nil => simp [linkEquation] at hq
    | cons x t =>
      obtain ⟨b, b', hb, hb', rfl⟩ := linkEquation_eq_some.mp hq
      have e := h x t ha b b' hb hb'
      simpa only [subst_familyOf] using e

/-- The substitution of a family solves the equations of the links of `as` exactly when the family
solves these links. -/
theorem solves_globalOf_iff (hT : T.WellFormed) {as : List (List α)}
    (has : ∀ a ∈ as, a ∈ T.addresses) {F : List α → Nat → Term Symbol} :
    Solves (T.equationsAt P as) (T.globalOf F) ↔
      ∀ x t, x :: t ∈ as → T.SolvesLink P F x t := by
  rw [solves_equationsAt_iff]
  refine forall_congr' fun x => forall_congr' fun t => forall_congr' fun hw => ?_
  exact solvesLink_congr (familyOf_globalOf (hT.tail (has _ hw)) F)
    (familyOf_globalOf (has _ hw) F)

/-- **Every system of links of the tree is solvable under (H)**: the tree is a matching, and a
unifier of its equations solves every part of them. -/
theorem solvable_equationsAt (hT : T.WellFormed) (hp : T.Partners P R) (hH : SatisfiesH P R)
    {as : List (List α)} (has : ∀ a ∈ as, a ∈ T.addresses) :
    ∃ ρ, Solves (T.equationsAt P as) ρ := by
  obtain ⟨ρ, hρ⟩ := hH _ (hT.isMatching hp)
  refine ⟨ρ, fun q hq => ?_⟩
  obtain ⟨a, ha, hq⟩ := List.mem_filterMap.mp hq
  cases a with
  | nil => simp [linkEquation] at hq
  | cons x t =>
    obtain ⟨b, b', hb, hb', rfl⟩ := linkEquation_eq_some.mp hq
    have hw := has _ ha
    exact Interaction.solves_equations_iff.mp hρ _ (linkOf_mem hw) _ _
      (Interaction.argument_eq_some.mpr ⟨b, by rw [literal_index (hT.tail hw)]; exact hb, rfl⟩)
      (Interaction.argument_eq_some.mpr ⟨b', by rw [literal_index hw]; exact hb', rfl⟩)

/-! ### Families within a height -/

variable {S S' : List α → Prop} {e e' : Nat} {F F' : List α → Nat → Term Symbol}

omit [DecidableEq α] in
theorem SolvedOn.mono (h : T.SolvedOn P R S e F) (he : e ≤ e') : T.SolvedOn P R S e' F where
  links := h.links
  heights := by
    intro a ha hs p b hb hR
    exact Nat.le_trans (h.heights ha hs hb hR) he

omit [DecidableEq α] in
theorem SolvedOn.anti (h : T.SolvedOn P R S e F) (hS : ∀ a, S' a → S a) :
    T.SolvedOn P R S' e F where
  links hw hs ht := h.links hw (hS _ hs) (hS _ ht)
  heights ha hs := h.heights ha (hS _ hs)

omit [DecidableEq α] in
theorem SolvedOn.congr (h : T.SolvedOn P R S e F) (hFF : ∀ a, S a → F' a = F a) :
    T.SolvedOn P R S e F' where
  links hw hs ht := (solvesLink_congr (hFF _ ht) (hFF _ hs)).mpr (h.links hw hs ht)
  heights := by
    intro a ha hs p b hb hR
    rw [hFF _ hs]
    exact h.heights ha hs hb hR

/-- The substitution of a family within `e` on `S` solves the links inside `S`. -/
theorem SolvedOn.solves (hT : T.WellFormed) (h : T.SolvedOn P R S e F) :
    Solves (T.equationsAt P (T.inside S)) (T.globalOf F) := by
  rw [solves_globalOf_iff hT fun a ha => (mem_inside.mp ha).1]
  intro x t hw
  obtain ⟨hw, hs, ht⟩ := mem_inside.mp hw
  exact h.links hw hs ht

/-- Under the substitution of a family within `e` on `S`, the arguments on `R` of the addresses of
`S` have height at most `e`. -/
theorem SolvedOn.height_le (h : T.SolvedOn P R S e F) {a : List α} (ha : a ∈ T.addresses)
    (hs : S a) {p : Nat} {b : Literal Symbol} (hb : literalAt P (T.label a) p = some b)
    (hR : R b.symbol) : height ((b.arg.rename (slot (T.index a))).subst (T.globalOf F)) ≤ e := by
  rw [subst_globalOf ha]
  exact h.heights ha hs hb hR

/-- A substitution that solves the links inside `S`, and gives the arguments on `R` of the
addresses of `S` height at most `e`, gives a family within `e` on `S`. -/
theorem solvedOn_familyOf {θ : Nat → Term Symbol}
    (hθ : Solves (T.equationsAt P (T.inside S)) θ)
    (hh : ∀ {a : List α}, a ∈ T.addresses → S a → ∀ {p : Nat} {b : Literal Symbol},
      literalAt P (T.label a) p = some b → R b.symbol →
        height ((b.arg.rename (slot (T.index a))).subst θ) ≤ e) :
    T.SolvedOn P R S e (T.familyOf θ) where
  links hw hs ht := solves_equationsAt_iff.mp hθ _ _ (mem_inside.mpr ⟨hw, hs, ht⟩)
  heights := by
    intro a ha hs p b hb hR
    rw [← subst_familyOf]
    exact hh ha hs hb hR

omit [DecidableEq α] in
/-- **Ground families**: a family within `d` on all addresses gives a family within `d` of ground
substitutions. A principal unifier of the links of the tree gives its arguments heights at most
those under the family, and sending every variable to the symbol `z` then keeps these heights. -/
theorem SolvedOn.exists_familyWithin (hT : T.WellFormed) (z : Symbol)
    {d : Nat} (h : T.SolvedOn P R (fun _ => True) d F) : ∃ F', FamilyWithin P R T d F' := by
  classical
  have hσ := h.solves hT
  obtain ⟨κ, hκ⟩ := Unifiers.exists_principal_of_solvable ⟨_, hσ⟩
  have hκ' := hκ.1.compose fun _ => .symbol z
  refine ⟨T.familyOf (compose κ fun _ => .symbol z), fun a y w => ?_, ?_, ?_⟩
  · exact Unifiers.absent_subst_symbol z w (κ _)
  · intro x t hw b b' hb hb'
    exact solves_equationsAt_iff.mp hκ' x t (mem_inside.mpr ⟨hw, trivial, trivial⟩) b b' hb hb'
  · intro a ha p b hb hR
    rw [← subst_familyOf]
    have e : (b.arg.rename (slot (T.index a))).subst (compose κ fun _ => .symbol z) =
        ((b.arg.rename (slot (T.index a))).subst κ).subst fun _ => .symbol z :=
      (Term.subst_comp κ _ _).symm
    rw [e, Unifiers.height_subst_symbol]
    exact Nat.le_trans (Unifiers.Principal.height_subst_le hκ hσ _)
      (h.height_le ha trivial hb hR)

end Families

/-! ## Splitting and gluing -/

section Splitting

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {T : AddressTree ι α}

/-- **The links inside the subtree at `g`** are those inside the strict descendants of `g` and
those of the children of `g`. -/
theorem mem_inside_subtree_iff {g : List α} {x : α} {t : List α} :
    x :: t ∈ T.inside (fun a => g <:+ a) ↔
      x :: t ∈ T.inside (fun a => g <:+ a ∧ a ≠ g) ++ T.children g := by
  simp only [List.mem_append, mem_inside, mem_children, List.tail_cons]
  constructor
  · rintro ⟨hw, hs, ht⟩
    by_cases htg : t = g
    · exact Or.inr ⟨hw, List.cons_ne_nil _ _, htg⟩
    · refine Or.inl ⟨hw, ⟨hs, fun e => ?_⟩, ht, htg⟩
      have hl := ht.length_le
      rw [← e] at hl
      simp only [List.length_cons] at hl
      omega
  · rintro (⟨hw, ⟨hs, -⟩, ht, -⟩ | ⟨hw, -, rfl⟩)
    · exact ⟨hw, hs, ht⟩
    · exact ⟨hw, List.suffix_cons _ _, List.suffix_refl _⟩

omit [DecidableEq α] in
/-- **The links inside the subtree at `g`**, for a descendant `x' :: (c₀ ++ g)` of `g`, are those
inside the context (the addresses that end with `g` but not with the descendant), those inside the
subtree at the descendant, and the link of the descendant. -/
theorem mem_inside_context_iff {g c₀ : List α} {x' : α} (hw : x' :: (c₀ ++ g) ∈ T.addresses)
    {x : α} {t : List α} :
    x :: t ∈ T.inside (fun a => g <:+ a) ↔
      x :: t ∈ (T.inside (fun a => g <:+ a ∧ ¬ x' :: (c₀ ++ g) <:+ a) ++
        T.inside (fun a => x' :: (c₀ ++ g) <:+ a)) ++ [x' :: (c₀ ++ g)] := by
  classical
  simp only [List.mem_append, List.mem_singleton, mem_inside, List.tail_cons]
  have hgg : g <:+ x' :: (c₀ ++ g) := ⟨x' :: c₀, rfl⟩
  constructor
  · rintro ⟨hxt, hs, ht⟩
    by_cases h₁ : x' :: (c₀ ++ g) <:+ t
    · exact Or.inl (Or.inr ⟨hxt, h₁.trans (List.suffix_cons _ _), h₁⟩)
    · by_cases h₂ : x' :: (c₀ ++ g) <:+ x :: t
      · rcases List.suffix_cons_iff.mp h₂ with e | h₃
        · exact Or.inr e.symm
        · exact absurd h₃ h₁
      · exact Or.inl (Or.inl ⟨hxt, ⟨hs, h₂⟩, ht, h₁⟩)
  · rintro ((⟨hxt, ⟨hs, -⟩, ht, -⟩ | ⟨hxt, hs, ht⟩) | e)
    · exact ⟨hxt, hs, ht⟩
    · exact ⟨hxt, hgg.trans hs, hgg.trans ht⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact ⟨hw, hgg, List.suffix_append c₀ g⟩

/-- The child of `g` above an address that ends with `g`: its suffix one step longer than `g`. -/
def childAbove (g a : List α) : List α :=
  a.drop (a.length - (g.length + 1))

omit [DecidableEq α] in
theorem childAbove_append (g c : List α) (y : α) : childAbove g (c ++ y :: g) = y :: g := by
  unfold childAbove
  rw [List.length_append, List.length_cons, Nat.add_sub_cancel, List.drop_left]

omit [DecidableEq α] in
theorem childAbove_self (g : List α) : childAbove g g = g := by
  simp [childAbove]

omit [DecidableEq α] in
/-- An address that ends with `g` and is not `g` lies below a child `y :: g` of `g`. -/
theorem exists_of_suffix_ne {g a : List α} (h : g <:+ a) (hne : a ≠ g) :
    ∃ c y, a = c ++ y :: g := by
  obtain ⟨d, rfl⟩ := h
  rcases List.eq_nil_or_concat d with rfl | ⟨c, y, rfl⟩
  · exact absurd rfl hne
  · exact ⟨c, y, by simp⟩

/-- **Gluing over the children**: families within `e` of the subtrees of the children of `g` glue
into a family within `e` on the strict descendants of `g`, which reads each address in the family
of the child of `g` above it. -/
theorem solvedOn_below_of_children (hT : T.WellFormed) {g : List α} {e : Nat}
    (G : List α → List α → Nat → Term Symbol)
    (hG : ∀ c ∈ T.children g, T.SolvedOn P R (fun a => c <:+ a) e (G c)) :
    T.SolvedOn P R (fun a => g <:+ a ∧ a ≠ g) e (fun a => G (childAbove g a) a) where
  links := by
    intro x t hw hs ht
    obtain ⟨c, y, rfl⟩ := exists_of_suffix_ne ht.1 ht.2
    have hch : y :: g ∈ T.children g :=
      mem_children.mpr ⟨hT.suffix_mem (hT.tail hw) (List.suffix_append c (y :: g)),
        List.cons_ne_nil _ _, rfl⟩
    have h₁ : G (childAbove g (c ++ y :: g)) (c ++ y :: g) = G (y :: g) (c ++ y :: g) := by
      rw [childAbove_append]
    have h₂ : G (childAbove g ((x :: c) ++ y :: g)) ((x :: c) ++ y :: g) =
        G (y :: g) ((x :: c) ++ y :: g) := by
      rw [childAbove_append]
    exact (solvesLink_congr (F := fun a => G (childAbove g a) a) (F' := G (y :: g)) h₁ h₂).mpr
      ((hG _ hch).links hw (List.suffix_append (x :: c) (y :: g)) (List.suffix_append c (y :: g)))
  heights := by
    intro a ha hs p b hb hR
    obtain ⟨c, y, rfl⟩ := exists_of_suffix_ne hs.1 hs.2
    have hch : y :: g ∈ T.children g :=
      mem_children.mpr ⟨hT.suffix_mem ha (List.suffix_append c (y :: g)), List.cons_ne_nil _ _,
        rfl⟩
    simp only [childAbove_append]
    exact (hG _ hch).heights ha (List.suffix_append c (y :: g)) hb hR

end Splitting

/-! ## Contexts and their closings -/

section Contexts

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

/-- **The context** between the address `g` and its descendant `x' :: (c₀ ++ g)`: the subtree at
`g`, rooted at `g`, without the subtree at the descendant. -/
def context (T : AddressTree ι α) (g c₀ : List α) (x' : α) : AddressTree ι α :=
  (T.below g).prune (x' :: c₀)

/-- The link of the closing of the context: from the occurrence of the parent `c₀` of the
descendant at the position of its link to the descendant, the paper's bottom occurrence, to the
occurrence of the root `g` at the position of its link to its parent, the top occurrence. -/
def closingLink (T : AddressTree ι α) (g c₀ : List α) (x' : α) : Link :=
  (⟨(T.context g c₀ x').index c₀, T.down (x' :: (c₀ ++ g))⟩, ⟨0, T.up g⟩)

/-- **The closing of the context**: the context with its closing link. -/
def closing (T : AddressTree ι α) (g c₀ : List α) (x' : α) :
    TranscendentalSyntax.Interaction ι :=
  (T.context g c₀ x').closeWith (T.closingLink g c₀ x')

variable {T : AddressTree ι α}

theorem context_label (g c₀ : List α) (x' : α) (c : List α) :
    (T.context g c₀ x').label c = T.label (c ++ g) :=
  below_label g c

theorem context_down (g c₀ : List α) (x' : α) (c : List α) :
    (T.context g c₀ x').down c = T.down (c ++ g) :=
  below_down g c

theorem context_up (g c₀ : List α) (x' : α) (c : List α) :
    (T.context g c₀ x').up c = T.up (c ++ g) :=
  below_up g c

theorem mem_context (hT : T.WellFormed) {g c₀ : List α} {x' : α} (hg : g ∈ T.addresses)
    {c : List α} :
    c ∈ (T.context g c₀ x').addresses ↔ c ++ g ∈ T.addresses ∧ ¬ x' :: c₀ <:+ c := by
  rw [context, mem_prune, mem_below hT hg]

theorem WellFormed.context (hT : T.WellFormed) (g c₀ : List α) (x' : α) :
    (T.context g c₀ x').WellFormed :=
  (hT.below g).prune (List.cons_ne_nil x' c₀)

theorem Partners.context (hp : T.Partners P R) (g c₀ : List α) (x' : α) :
    (T.context g c₀ x').Partners P R :=
  Partners.prune (T := T.below g) (Partners.below hp g) _

/-- **The closing of a context is a connected matching of cycle rank `1`**, for an address `g`
other than the root and a descendant `x' :: (c₀ ++ g)` with the index of `g` and the position of
its link to its parent. -/
theorem isMatching_closing (hT : T.WellFormed) (hp : T.Partners P R) {g c₀ : List α} {x' : α}
    (hg : g ∈ T.addresses) (hg₀ : g ≠ []) (hw : x' :: (c₀ ++ g) ∈ T.addresses)
    (hkey : T.label (x' :: (c₀ ++ g)) = T.label g ∧ T.up (x' :: (c₀ ++ g)) = T.up g) :
    IsMatching P R (T.closing g c₀ x') := by
  have hU := hT.context g c₀ x'
  have hc₀ : c₀ ∈ (T.context g c₀ x').addresses := by
    refine (mem_context hT hg).mpr ⟨hT.tail hw, fun h => ?_⟩
    have hl := h.length_le
    simp only [List.length_cons] at hl
    omega
  have hnil := hU.root_mem
  have hidx := hU.index_root
  obtain ⟨y, s, rfl⟩ := List.exists_cons_of_ne_nil hg₀
  refine hU.isMatching_closeWith (hp.context _ c₀ x') ?_ ?_ ?_ ?_
  · intro h
    obtain ⟨x, t, hxt, ho⟩ := mem_endpoints.mp h
    have hxt' := (mem_context hT hg).mp hxt
    rcases ho with ho | ho
    · have e₁ : (T.context (y :: s) c₀ x').index c₀ = (T.context (y :: s) c₀ x').index t :=
        congrArg Occurrence.inst ho
      have e₂ : T.down (x' :: (c₀ ++ y :: s)) = (T.context (y :: s) c₀ x').down (x :: t) :=
        congrArg Occurrence.pos ho
      have htc := index_inj hc₀ (hU.tail hxt) e₁
      subst htc
      rw [context_down] at e₂
      have hx := hT.siblings hw hxt'.1 e₂
      subst hx
      exact hxt'.2 List.suffix_rfl
    · have e₁ : (T.context (y :: s) c₀ x').index c₀ = (T.context (y :: s) c₀ x').index (x :: t) :=
        congrArg Occurrence.inst ho
      have e₂ : T.down (x' :: (c₀ ++ y :: s)) = (T.context (y :: s) c₀ x').up (x :: t) :=
        congrArg Occurrence.pos ho
      have htc := index_inj hc₀ hxt e₁
      subst htc
      rw [context_up] at e₂
      exact hT.apart hw e₂
  · intro h
    obtain ⟨x, t, hxt, ho⟩ := mem_endpoints.mp h
    rcases ho with ho | ho
    · have e₁ : 0 = (T.context (y :: s) c₀ x').index t := congrArg Occurrence.inst ho
      have e₂ : T.up (y :: s) = (T.context (y :: s) c₀ x').down (x :: t) :=
        congrArg Occurrence.pos ho
      have ht₀ : t = [] := index_inj (hU.tail hxt) hnil (e₁.symm.trans hidx.symm)
      subst ht₀
      rw [context_down] at e₂
      exact hT.apart ((mem_context hT hg).mp hxt).1 e₂.symm
    · have e₁ : 0 = (T.context (y :: s) c₀ x').index (x :: t) := congrArg Occurrence.inst ho
      exact List.cons_ne_nil _ _ (index_inj hxt hnil (e₁.symm.trans hidx.symm))
  · intro ho
    have e₁ : (T.context (y :: s) c₀ x').index c₀ = 0 := congrArg Occurrence.inst ho
    have e₂ : T.down (x' :: (c₀ ++ y :: s)) = T.up (y :: s) := congrArg Occurrence.pos ho
    have hc : c₀ = [] := index_inj hc₀ hnil (e₁.trans hidx.symm)
    subst hc
    exact hT.apart hw e₂
  · obtain ⟨a, b, h₁, h₂, hR, hab⟩ := hp hw
    refine ⟨a, b, ?_, ?_, hR, hab⟩
    · change (T.context (y :: s) c₀ x').toInteraction.literal P
        ⟨(T.context (y :: s) c₀ x').index c₀, _⟩ = _
      rw [literal_index hc₀, context_label]
      exact h₁
    · have hl := literal_index (P := P) hnil (T.up (y :: s))
      rw [hidx, context_label, List.nil_append] at hl
      change (T.context (y :: s) c₀ x').toInteraction.literal P ⟨0, T.up (y :: s)⟩ = _
      rw [hl, ← hkey.1, ← hkey.2]
      exact h₂

theorem connected_closing (hT : T.WellFormed) (g c₀ : List α) (x' : α) :
    Connected (T.closing g c₀ x') :=
  (hT.context g c₀ x').connected_closeWith _

theorem cycleRank_closing (hT : T.WellFormed) (g c₀ : List α) (x' : α) :
    cycleRank (T.closing g c₀ x') = 1 :=
  (hT.context g c₀ x').cycleRank_closeWith _

omit [DecidableEq α] in
theorem take_append_length (c g : List α) : (c ++ g).take ((c ++ g).length - g.length) = c := by
  rw [List.length_append, Nat.add_sub_cancel, List.take_left]

omit [DecidableEq α] in
theorem suffix_append_right_of_suffix {c d : List α} (h : c <:+ d) (g : List α) :
    c ++ g <:+ d ++ g := by
  obtain ⟨l, rfl⟩ := h
  exact ⟨l, by simp⟩

/-- **A family of the context reads on the addresses of the tree**: a family within `d` of the
context gives a family within `d` on the addresses that end with `g` but not with the descendant,
each address `c ++ g` being read at the address `c` of the context. -/
theorem FamilyWithin.solvedOn_context (hT : T.WellFormed) {g c₀ : List α} {x' : α}
    (hg : g ∈ T.addresses) {d : Nat} {F : List α → Nat → Term Symbol}
    (hF : FamilyWithin P R (T.context g c₀ x') d F) :
    T.SolvedOn P R (fun a => g <:+ a ∧ ¬ x' :: (c₀ ++ g) <:+ a) d
      (fun a => F (a.take (a.length - g.length))) where
  links := by
    intro x t hw hs ht b b' hb hb'
    obtain ⟨t₀, rfl⟩ := ht.1
    have hm : x :: t₀ ∈ (T.context g c₀ x').addresses :=
      (mem_context hT hg).mpr ⟨hw, fun h => hs.2 (suffix_append_right_of_suffix h g)⟩
    have e₁ : (t₀ ++ g).take ((t₀ ++ g).length - g.length) = t₀ := take_append_length t₀ g
    have e₂ : (x :: (t₀ ++ g)).take ((x :: (t₀ ++ g)).length - g.length) = x :: t₀ :=
      take_append_length (x :: t₀) g
    simp only [e₁, e₂]
    have hl := hF.links hm (b := b) (b' := b')
    rw [context_label, context_down, context_label, context_up] at hl
    exact hl hb hb'
  heights := by
    intro a ha hs p b hb hR
    obtain ⟨a₀, rfl⟩ := hs.1
    have hm : a₀ ∈ (T.context g c₀ x').addresses :=
      (mem_context hT hg).mpr ⟨ha, fun h => hs.2 (suffix_append_right_of_suffix h g)⟩
    have e : (a₀ ++ g).take ((a₀ ++ g).length - g.length) = a₀ := take_append_length a₀ g
    simp only [e]
    have hh := hF.heights hm (p := p) (b := b)
    rw [context_label] at hh
    exact hh hb hR

end Contexts

end AddressTree

end Matchings
end Contraction
