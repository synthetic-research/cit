import TranscendentalSyntax.Staging.Conditions
import TranscendentalSyntax.Staging.Expansion
import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Interactions.Connectivity
import TranscendentalSyntax.Interactions.Slots

/-!
# The blocks of a direct interaction

Let `δ` be an interaction over the direct programme `direct Ψ' Ψ`, where the first stage `Ψ`
is executed on the symbols `A`. A link of `δ` is *inner* when it joins two instances of
clauses of `Ψ` on a symbol of `A`. Two instances are in one *unit* when inner links join
them: an instance of the rest `Ψ'` is a unit on its own, and the units of instances of `Ψ`
are the *blocks* of `δ`, the paper's Definition 4.1 (`def:blocks`) when `A` holds of every
symbol. Each unit is listed in increasing order (`unitOf`), is started by its least instance
(`Starts`, `lead`), and is numbered by its starter among all starters (`unitIndex`).

`blockOf δ s` is the block of instance `s` as an interaction over `Ψ`: the instances of the
block, numbered by their places in it, with the inner links between them. This module
proves the paper's Lemma 4.6 (`lem:contraction`), item 1, part of item F36 of its appendix
on Lean declarations: when `δ` is admissible on `C ⊇ A`, each block is admissible on `A`
(`admissible_blockOf`), and it is solvable when `δ` is (`solvable_blockOf`). It is complete

* for closure on `A`, when `δ` is complete for closure on `C` and no literal of `Ψ'` has a
  symbol of `A` (`Private`; `complete_blockOf_closed`);
* for structural maximality on `A`, when `δ` is structurally maximal on `C` and no literal of
  `Ψ` with a symbol of `A` is complementary both to a literal of `Ψ` and to a literal of
  `Ψ'`: the paper's condition (Sep) of Definition 4.3 (`def:conditions`), restricted to the
  symbols of `A` (`Separated`; `complete_blockOf_maximal`).

The paper states item 1 for its star bracketing, where `A` and `C` both hold of every
symbol. Here `A ⊆ C`: links of `δ` between two instances of `Ψ` on symbols outside `A` are
not inner, and join two blocks or one block to itself.

The units and blocks, and the facts about them, hold for any predicate `L` on links: in
namespace `ByLinks`, a link is inner when it joins two instances of `Ψ` and satisfies `L`.
The definitions named above are definitionally those of `ByLinks` at
`L := OnSymbols Ψ' Ψ A δ`, the links whose first end holds a literal with a symbol of `A`,
and their theorems, except `inner_of_link` and those on completeness, are the general ones
at that predicate. A block along `L` is admissible on `A` when the links that satisfy `L`
are on symbols of `A` (`ByLinks.admissible_blockOf`).
-/

namespace TranscendentalSyntax

universe u u' v

namespace Staging

open FiniteUnification Interaction

variable {ι : Type u} {ι' : Type u'} {Symbol : Type v}

/-! ### Numbers below a bound with a property -/

/-- In the list of the numbers below `N` that satisfy `p`, a number `n < N` that satisfies
`p` stands at the place counted by the numbers below `n` that satisfy `p`. -/
theorem getElem?_filter_range {p : Nat → Bool} {n N : Nat} (hn : n < N) (hp : p n = true) :
    ((List.range N).filter p)[((List.range n).filter p).length]? = some n := by
  obtain ⟨d, rfl⟩ : ∃ d, N = n + 1 + d := ⟨N - (n + 1), by omega⟩
  rw [List.range_add, List.range_succ, List.filter_append, List.filter_append,
    List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  simp [hp]

theorem nodup_filter_range (p : Nat → Bool) (N : Nat) : ((List.range N).filter p).Nodup :=
  List.nodup_range.sublist List.filter_sublist

/-- The number at a place of the list of the numbers below `N` that satisfy `p` has that
place as its count. -/
theorem length_filter_range_getElem {p : Nat → Bool} {N a : Nat}
    (ha : a < ((List.range N).filter p).length) :
    ((List.range ((List.range N).filter p)[a]).filter p).length = a := by
  have hmem := List.mem_filter.1 (List.getElem_mem ha)
  have h1 := getElem?_filter_range (List.mem_range.1 hmem.1) hmem.2
  rw [← List.getElem?_eq_getElem ha] at h1
  exact ((List.Nodup.getElem?_inj ha (nodup_filter_range p N)).1 h1.symm).symm

theorem length_filter_range_lt {p : Nat → Bool} {n N : Nat} (hn : n < N) (hp : p n = true) :
    ((List.range n).filter p).length < ((List.range N).filter p).length :=
  (List.getElem?_eq_some_iff.1 (getElem?_filter_range hn hp)).1

/-- Mapping a list by a function that is defined on each of its members keeps one value per
member, in order. -/
private theorem getElem?_filterMap_all {α β : Type _} (f : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, (f a).isSome) → ∀ p : Nat, (l.filterMap f)[p]? = l[p]?.bind f
  | [], _, p => by simp
  | a :: l, h, p => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (by simp))
      have ih := getElem?_filterMap_all f l (fun a' ha' => h a' (by simp [ha']))
      cases p with
      | zero => simp [hb]
      | succ p => simp [hb, ih p]

private theorem length_filterMap_all {α β : Type _} (f : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, (f a).isSome) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | a :: l, h => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (by simp))
      have ih := length_filterMap_all f l (fun a' ha' => h a' (by simp [ha']))
      simp [hb, ih]

/-- Keeping fewer members keeps fewer of what they contribute. -/
theorem sublist_flatMap {α β : Type _} (g : α → List β) {l₁ l₂ : List α}
    (h : l₁.Sublist l₂) : (l₁.flatMap g).Sublist (l₂.flatMap g) := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons a _ ih => exact ih.trans (List.sublist_append_right (g a) _)
  | cons_cons a _ ih => exact ih.append_left (g a)

/-- A map that is injective on the members of a list without repetitions keeps it without
repetitions. -/
theorem nodup_map_of_injOn {α β : Type _} {f : α → β} {l : List α} (hl : l.Nodup)
    (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup :=
  List.pairwise_map.2 (hl.imp_of_mem fun ha hb hne he => hne (hf _ ha _ hb he))

/-! ### Instances of the first stage -/

section FirstStage

variable (δ : Interaction (ι' ⊕ ι))

/-- Instance `n` of `δ` is an instance of a clause of the first stage. -/
def IsInr (n : Nat) : Prop := ∃ i, δ.instances[n]? = some (.inr i)

/-- The first-stage index of instance `m`, when it is an instance of a first-stage clause. -/
def inrLabel (m : Nat) : Option ι :=
  match δ.instances[m]? with
  | some (.inr i) => some i
  | _ => none

variable {δ}

/-- An instance of the first stage is an instance of `δ`. -/
theorem IsInr.lt {n : Nat} (h : IsInr δ n) : n < δ.instances.length := by
  obtain ⟨i, hi⟩ := h
  exact (List.getElem?_eq_some_iff.1 hi).1

/-- An instance of the rest is not an instance of the first stage. -/
theorem not_isInr_of_inl {n : Nat} {j : ι'} (h : δ.instances[n]? = some (.inl j)) :
    ¬ IsInr δ n := by
  rintro ⟨i, hi⟩
  rw [h] at hi
  cases hi

/-- `inrLabel` reads the index of an instance of the first stage. -/
theorem inrLabel_eq_some {m : Nat} {i : ι} :
    inrLabel δ m = some i ↔ δ.instances[m]? = some (.inr i) := by
  unfold inrLabel
  rcases h : δ.instances[m]? with _ | (j | i') <;> simp

end FirstStage

/-! ### Units and blocks along any links -/

namespace ByLinks

section Units

variable (L : Link → Prop) (δ : Interaction (ι' ⊕ ι))

/-- A link of `δ` is inner for `L` when it joins two instances of clauses of the first
stage and satisfies `L`. -/
def Inner (l : Link) : Prop := IsInr δ l.1.inst ∧ IsInr δ l.2.inst ∧ L l

/-- `Inner` as a test. -/
noncomputable def innerTest (l : Link) : Bool :=
  @decide (Inner L δ l) (Classical.propDecidable _)

/-- The inner part of `δ`: its instances, with its inner links only. -/
noncomputable def innerPart : Interaction (ι' ⊕ ι) :=
  ⟨δ.instances, δ.links.filter (innerTest L δ)⟩

/-- Two instances of `δ` are in one unit when inner links join them. -/
def Same (n m : Nat) : Prop := (innerPart L δ).Reaches n m

/-- `Same` as a test. -/
noncomputable def sameTest (n m : Nat) : Bool :=
  @decide (Same L δ n m) (Classical.propDecidable _)

/-- The unit of instance `n`: the instances in one unit with it, in increasing order. -/
noncomputable def unitOf (n : Nat) : List Nat :=
  (List.range δ.instances.length).filter (sameTest L δ n)

/-- The place of instance `m` in the unit of instance `n`: the number of instances of that
unit below `m`. -/
noncomputable def place (n m : Nat) : Nat :=
  ((List.range m).filter (sameTest L δ n)).length

/-- Instance `m` starts its unit: no smaller instance is in its unit. -/
def Starts (m : Nat) : Prop := ∀ m' < m, ¬ Same L δ m' m

/-- `Starts` as a test. -/
noncomputable def startsTest (m : Nat) : Bool :=
  @decide (Starts L δ m) (Classical.propDecidable _)

/-- The instances that start their units, in increasing order: one for each unit. -/
noncomputable def starters : List Nat :=
  (List.range δ.instances.length).filter (startsTest L δ)

/-- The number of the unit that instance `m` starts, among all units. -/
noncomputable def unitIndex (m : Nat) : Nat :=
  ((List.range m).filter (startsTest L δ)).length

/-- The instance that starts the unit of instance `n`. -/
noncomputable def lead (n : Nat) : Nat := (unitOf L δ n)[0]?.getD n

/-- Where an occurrence of `δ` goes in the block of instance `s`: to its instance's place. -/
noncomputable def toBlock (s : Nat) (o : Occurrence) : Occurrence :=
  ⟨place L δ s o.inst, o.pos⟩

/-- The block of instance `s`, as an interaction over the first-stage programme: the
instances of its unit, numbered by their places, with the inner links between them. -/
noncomputable def blockOf (s : Nat) : Interaction ι where
  instances := (unitOf L δ s).filterMap (inrLabel δ)
  links := ((innerPart L δ).links.filter fun l => sameTest L δ s l.1.inst).map
    fun l => (toBlock L δ s l.1, toBlock L δ s l.2)

variable {L δ}

variable {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}

/-- `innerTest` decides `Inner`. -/
theorem innerTest_eq_true {l : Link} : innerTest L δ l = true ↔ Inner L δ l :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- `sameTest` decides `Same`. -/
theorem sameTest_eq_true {n m : Nat} : sameTest L δ n m = true ↔ Same L δ n m :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- `startsTest` decides `Starts`. -/
theorem startsTest_eq_true {m : Nat} : startsTest L δ m = true ↔ Starts L δ m :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- The links of the inner part are the inner links of `δ`. -/
theorem mem_innerPart_links {l : Link} :
    l ∈ (innerPart L δ).links ↔ l ∈ δ.links ∧ Inner L δ l := by
  show l ∈ δ.links.filter _ ↔ _
  rw [List.mem_filter, innerTest_eq_true]

/-- Each instance is in one unit with itself. -/
theorem Same.refl (n : Nat) : Same L δ n n := Reaches.refl n

/-- Being in one unit is symmetric. -/
theorem Same.symm {n m : Nat} (h : Same L δ n m) : Same L δ m n :=
  Reaches.symm (δ := innerPart L δ) h

/-- Being in one unit is transitive. -/
theorem Same.trans {n m k : Nat} (h : Same L δ n m) (h' : Same L δ m k) :
    Same L δ n k :=
  Reaches.trans (δ := innerPart L δ) h h'

/-- The two ends of an inner link are in one unit. -/
theorem same_of_inner {l : Link} (hl : l ∈ δ.links) (hi : Inner L δ l) :
    Same L δ l.1.inst l.2.inst :=
  Reaches.single ⟨l, mem_innerPart_links.2 ⟨hl, hi⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- An instance in one unit with another is that instance, or both are instances of the
first stage. -/
theorem Same.eq_or_inr {n m : Nat} (h : Same L δ n m) :
    m = n ∨ (IsInr δ n ∧ IsInr δ m) := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail m k _ hadj ih =>
      obtain ⟨l, hl, hends⟩ := hadj
      obtain ⟨-, h1, h2, -⟩ := mem_innerPart_links.1 hl
      have hmk : IsInr δ m ∧ IsInr δ k := by
        rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact ⟨e1 ▸ h1, e2 ▸ h2⟩
        · exact ⟨e2 ▸ h2, e1 ▸ h1⟩
      rcases ih with rfl | ⟨hn, -⟩
      · exact Or.inr hmk
      · exact Or.inr ⟨hn, hmk.2⟩

/-- An instance in one unit with an instance of the first stage is one too. -/
theorem IsInr.of_same {s m : Nat} (hs : IsInr δ s) (h : Same L δ s m) : IsInr δ m := by
  rcases h.eq_or_inr with rfl | ⟨-, hm⟩
  · exact hs
  · exact hm

/-- An instance in one unit with an instance of `δ` is an instance of `δ`. -/
theorem Same.lt {n m : Nat} (h : Same L δ n m) (hn : n < δ.instances.length) :
    m < δ.instances.length := by
  rcases h.eq_or_inr with rfl | ⟨-, hm⟩
  · exact hn
  · exact hm.lt

/-- An instance of the rest is a unit on its own. -/
theorem same_inl_iff {n m : Nat} {j : ι'} (h : δ.instances[n]? = some (.inl j)) :
    Same L δ n m ↔ m = n := by
  constructor
  · intro hs
    rcases hs.eq_or_inr with h' | ⟨hn, -⟩
    · exact h'
    · exact absurd hn (not_isInr_of_inl h)
  · rintro rfl
    exact Same.refl _

/-- The unit of instance `n` lists the instances in one unit with it. -/
theorem mem_unitOf {n m : Nat} :
    m ∈ unitOf L δ n ↔ m < δ.instances.length ∧ Same L δ n m := by
  unfold unitOf
  rw [List.mem_filter, List.mem_range, sameTest_eq_true]

/-- An instance in the unit of `n` stands in it at its place. -/
theorem getElem?_unitOf_place {n m : Nat} (hm : m < δ.instances.length)
    (h : Same L δ n m) : (unitOf L δ n)[place L δ n m]? = some m :=
  getElem?_filter_range hm (sameTest_eq_true.2 h)

/-- The member of a unit at a place has that place. -/
theorem place_getElem_unitOf {n a : Nat} (ha : a < (unitOf L δ n).length) :
    place L δ n (unitOf L δ n)[a] = a :=
  length_filter_range_getElem ha

/-- The place of an instance in a unit is a place of the unit. -/
theorem place_lt_length {n m : Nat} (hm : m < δ.instances.length) (h : Same L δ n m) :
    place L δ n m < (unitOf L δ n).length :=
  length_filter_range_lt hm (sameTest_eq_true.2 h)

/-- Two instances in one unit at the same place are equal. -/
theorem place_inj {n m m' : Nat} (hm : m < δ.instances.length) (hm' : m' < δ.instances.length)
    (h : Same L δ n m) (h' : Same L δ n m')
    (he : place L δ n m = place L δ n m') : m = m' := by
  have h1 := getElem?_unitOf_place hm h
  rw [he, getElem?_unitOf_place hm' h'] at h1
  exact (Option.some.inj h1).symm

/-- The place in a unit of its member at a place. -/
theorem getElem?_unitOf {n a : Nat} (ha : a < (unitOf L δ n).length) :
    ∃ m, (unitOf L δ n)[a]? = some m ∧ m < δ.instances.length ∧ Same L δ n m ∧
      place L δ n m = a :=
  ⟨_, List.getElem?_eq_getElem ha, (mem_unitOf.1 (List.getElem_mem ha)).1,
    (mem_unitOf.1 (List.getElem_mem ha)).2, place_getElem_unitOf ha⟩

/-- Instances in one unit test the same instances for being in their unit. -/
theorem sameTest_congr {n n' : Nat} (h : Same L δ n n') :
    sameTest L δ n = sameTest L δ n' := by
  funext m
  rw [Bool.eq_iff_iff, sameTest_eq_true, sameTest_eq_true]
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-- Instances in one unit have the same unit. -/
theorem unitOf_congr {n n' : Nat} (h : Same L δ n n') :
    unitOf L δ n = unitOf L δ n' := by
  unfold unitOf
  rw [sameTest_congr h]

/-- Instances in one unit give the same places. -/
theorem place_congr {n n' : Nat} (h : Same L δ n n') :
    place L δ n = place L δ n' := by
  funext m
  unfold place
  rw [sameTest_congr h]

/-! #### Starters -/

/-- An instance at place `0` of its own unit starts it. -/
theorem starts_of_place {s : Nat} (h0 : place L δ s s = 0) : Starts L δ s := by
  intro m' hm' hsame
  have hmem : m' ∈ (List.range s).filter (sameTest L δ s) :=
    List.mem_filter.2 ⟨List.mem_range.2 hm', sameTest_eq_true.2 hsame.symm⟩
  have := List.length_pos_of_mem hmem
  unfold place at h0
  omega

/-- An instance that starts its unit is at place `0` of it. -/
theorem place_self_of_starts {s : Nat} (h : Starts L δ s) : place L δ s s = 0 := by
  unfold place
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro m' hm' ht
  exact h m' (List.mem_range.1 hm') (sameTest_eq_true.1 ht).symm

/-- The lead of an instance is an instance in one unit with it that starts the unit. -/
theorem lead_spec {n : Nat} (hn : n < δ.instances.length) :
    lead L δ n < δ.instances.length ∧ Same L δ (lead L δ n) n ∧
      Starts L δ (lead L δ n) := by
  have h0 : 0 < (unitOf L δ n).length :=
    List.length_pos_of_mem (mem_unitOf.2 ⟨hn, Same.refl n⟩)
  obtain ⟨m, hm, hmN, hsm, hp⟩ := getElem?_unitOf h0
  have hlead : lead L δ n = m := by
    unfold lead
    rw [hm]
    rfl
  rw [hlead]
  refine ⟨hmN, hsm.symm, starts_of_place ?_⟩
  rw [← place_congr hsm]
  exact hp

/-- The starter of a unit leads each of its instances. -/
theorem lead_eq_of_starts {s n : Nat} (hs : Starts L δ s) (h : Same L δ s n)
    (hn : n < δ.instances.length) : lead L δ n = s := by
  obtain ⟨-, h1, h2⟩ := lead_spec hn
  have hsl : Same L δ s (lead L δ n) := h.trans h1.symm
  rcases Nat.lt_trichotomy s (lead L δ n) with hlt | heq | hgt
  · exact absurd hsl (h2 s hlt)
  · exact heq.symm
  · exact absurd hsl.symm (hs _ hgt)

/-- Instances in one unit have the same lead. -/
theorem lead_congr {n n' : Nat} (hn : n < δ.instances.length) (h : Same L δ n n') :
    lead L δ n' = lead L δ n := by
  obtain ⟨-, h1, h2⟩ := lead_spec hn
  exact lead_eq_of_starts h2 (h1.trans h) (h.lt hn)

/-- An instance of the rest starts its unit. -/
theorem starts_inl {n : Nat} {j : ι'} (h : δ.instances[n]? = some (.inl j)) :
    Starts L δ n := by
  intro m' hm' hs
  have := (same_inl_iff h).1 hs.symm
  omega

/-- An instance of the rest leads its own unit. -/
theorem lead_inl {n : Nat} {j : ι'} (h : δ.instances[n]? = some (.inl j)) :
    lead L δ n = n :=
  lead_eq_of_starts (starts_inl h) (Same.refl n) (List.getElem?_eq_some_iff.1 h).1

/-- The places of a unit of an instance of the rest: only `0`. -/
theorem lt_length_unitOf_inl {n a : Nat} {j : ι'} (h : δ.instances[n]? = some (.inl j)) :
    a < (unitOf L δ n).length ↔ a = 0 := by
  constructor
  · intro ha
    obtain ⟨m, -, -, hsm, hp⟩ := getElem?_unitOf ha
    rw [(same_inl_iff h).1 hsm, place_self_of_starts (starts_inl h)] at hp
    exact hp.symm
  · rintro rfl
    exact List.length_pos_of_mem
      (mem_unitOf.2 ⟨(List.getElem?_eq_some_iff.1 h).1, Same.refl n⟩)

/-- The starters are the instances that start their units. -/
theorem mem_starters {s : Nat} :
    s ∈ starters L δ ↔ s < δ.instances.length ∧ Starts L δ s := by
  unfold starters
  rw [List.mem_filter, List.mem_range, startsTest_eq_true]

/-- An instance that starts its unit stands among the starters at the number of its
unit. -/
theorem getElem?_starters {s : Nat} (hs : s < δ.instances.length) (h : Starts L δ s) :
    (starters L δ)[unitIndex L δ s]? = some s :=
  getElem?_filter_range hs (startsTest_eq_true.2 h)

/-- Each place of the list of starters holds an instance that starts its unit and has
that place as its number. -/
theorem getElem?_starters_of_lt {u : Nat} (hu : u < (starters L δ).length) :
    ∃ s, (starters L δ)[u]? = some s ∧ s < δ.instances.length ∧ Starts L δ s ∧
      unitIndex L δ s = u :=
  ⟨_, List.getElem?_eq_getElem hu, (mem_starters.1 (List.getElem_mem hu)).1,
    (mem_starters.1 (List.getElem_mem hu)).2, length_filter_range_getElem hu⟩

/-- The number of a unit is below the number of units. -/
theorem unitIndex_lt {s : Nat} (hs : s < δ.instances.length) (h : Starts L δ s) :
    unitIndex L δ s < (starters L δ).length :=
  length_filter_range_lt hs (startsTest_eq_true.2 h)

/-- Instance `0` starts its unit. -/
theorem starts_zero : Starts L δ 0 := fun _ h => absurd h (Nat.not_lt_zero _)

/-- The unit that instance `0` starts has number `0`. -/
theorem unitIndex_zero : unitIndex L δ 0 = 0 := rfl

/-- Instance `0` leads its unit. -/
theorem lead_zero (h : 0 < δ.instances.length) : lead L δ 0 = 0 :=
  lead_eq_of_starts starts_zero (Same.refl 0) h

/-! #### The block of an instance -/

/-- The block of an instance of the first stage has at each place the index of the member
of the unit at that place. -/
theorem getElem?_blockOf {s : Nat} (hs : IsInr δ s) (a : Nat) :
    (blockOf L δ s).instances[a]? = (unitOf L δ s)[a]?.bind (inrLabel δ) := by
  apply getElem?_filterMap_all
  intro m hm
  obtain ⟨i, hi⟩ := IsInr.of_same hs (mem_unitOf.1 hm).2
  rw [inrLabel_eq_some.2 hi]
  rfl

/-- The block of an instance of the first stage has one instance for each member of its
unit. -/
theorem length_blockOf {s : Nat} (hs : IsInr δ s) :
    (blockOf L δ s).instances.length = (unitOf L δ s).length := by
  apply length_filterMap_all
  intro m hm
  obtain ⟨i, hi⟩ := IsInr.of_same hs (mem_unitOf.1 hm).2
  rw [inrLabel_eq_some.2 hi]
  rfl

/-- An instance of the first stage stands in the block of its unit at its place, with
its index. -/
theorem getElem?_blockOf_place {s m : Nat} {i : ι} (hs : IsInr δ s) (h : Same L δ s m)
    (hi : δ.instances[m]? = some (.inr i)) :
    (blockOf L δ s).instances[place L δ s m]? = some i := by
  rw [getElem?_blockOf hs, getElem?_unitOf_place (IsInr.lt ⟨i, hi⟩) h, Option.bind_some,
    inrLabel_eq_some.2 hi]

/-- The links of a block are the inner links of `δ` at its unit, carried to the places. -/
theorem mem_blockOf_links {s : Nat} {l' : Link} :
    l' ∈ (blockOf L δ s).links ↔ ∃ l ∈ δ.links, Inner L δ l ∧
      Same L δ s l.1.inst ∧ l' = (toBlock L δ s l.1, toBlock L δ s l.2) := by
  show l' ∈ List.map _ (List.filter _ _) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨hl, hs⟩ := List.mem_filter.1 hl
    obtain ⟨hl, hi⟩ := mem_innerPart_links.1 hl
    exact ⟨l, hl, hi, sameTest_eq_true.1 hs, rfl⟩
  · rintro ⟨l, hl, hi, hs, rfl⟩
    exact ⟨l, List.mem_filter.2 ⟨mem_innerPart_links.2 ⟨hl, hi⟩, sameTest_eq_true.2 hs⟩, rfl⟩

/-- An occurrence of the block shows the item of the occurrence of `δ` at the same
instance and position. -/
theorem item_blockOf {s m : Nat} (hs : IsInr δ s) (h : Same L δ s m) (p : Nat) :
    (blockOf L δ s).item Ψ ⟨place L δ s m, p⟩ = δ.item (direct Ψ' Ψ) ⟨m, p⟩ := by
  obtain ⟨i, hi⟩ := IsInr.of_same hs h
  show ((blockOf L δ s).instances[place L δ s m]?).bind _ =
    (δ.instances[m]?).bind _
  rw [getElem?_blockOf_place hs h hi, hi]
  rfl

/-- An occurrence of the block holds the literal of the occurrence of `δ` at the same
instance and position. -/
theorem literal_blockOf {s m : Nat} (hs : IsInr δ s) (h : Same L δ s m) (p : Nat) :
    (blockOf L δ s).literal Ψ ⟨place L δ s m, p⟩ =
      δ.literal (direct Ψ' Ψ) ⟨m, p⟩ := by
  unfold Interaction.literal
  rw [item_blockOf hs h]

/-- An occurrence of `δ` at an instance of the block shows in the block what it shows in
`δ`, under the substitution that renames each place of the block to its instance. -/
theorem itemWith_blockOf {s m : Nat} (hs : IsInr δ s) (h : Same L δ s m)
    (hm : m < δ.instances.length) (σ : Nat → Term Symbol) (p : Nat) :
    (blockOf L δ s).itemWith Ψ
        (fun v => σ (renameSlots (fun a => (unitOf L δ s).getD a 0) v))
        ⟨place L δ s m, p⟩ =
      δ.itemWith (direct Ψ' Ψ) σ ⟨m, p⟩ := by
  unfold itemWith
  rw [item_blockOf hs h]
  congr 1
  funext x
  rw [Item.rename_subst, Item.rename_subst]
  apply Item.subst_congr
  intro y
  rw [renameSlots_slot, List.getD_eq_getElem?_getD, getElem?_unitOf_place hm h]
  rfl

/-- In an admissible interaction, a path of inner links from an instance of a block stays
in the block, and is a path of the block. -/
theorem reaches_blockOf {s m₁ m₂ : Nat} (h : (innerPart L δ).Reaches m₁ m₂)
    (h₁ : Same L δ s m₁) :
    (blockOf L δ s).Reaches (place L δ s m₁) (place L δ s m₂) := by
  induction h with
  | refl => exact Reaches.refl _
  | @tail m k hm hadj ih =>
      refine Reaches.tail ih ?_
      obtain ⟨l, hl, hends⟩ := hadj
      obtain ⟨hl', hi⟩ := mem_innerPart_links.1 hl
      have hsm : Same L δ s m := h₁.trans hm
      have h12 := same_of_inner hl' hi
      have hs1 : Same L δ s l.1.inst := by
        rcases hends with ⟨e1, -⟩ | ⟨-, e2⟩
        · exact e1 ▸ hsm
        · exact (e2 ▸ hsm).trans h12.symm
      refine ⟨_, mem_blockOf_links.2 ⟨l, hl', hi, hs1, rfl⟩, ?_⟩
      rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨by simp [toBlock, e1], by simp [toBlock, e2]⟩
      · exact Or.inr ⟨by simp [toBlock, e1], by simp [toBlock, e2]⟩

/-- The links at an occurrence of a block are inner links of `δ` at its instance. -/
theorem mem_endpoints_blockOf {s m p : Nat} (hm : m < δ.instances.length)
    (h : Same L δ s m) :
    (⟨place L δ s m, p⟩ : Occurrence) ∈ (blockOf L δ s).endpoints ↔
      ∃ l ∈ δ.links, Inner L δ l ∧ ((⟨m, p⟩ : Occurrence) = l.1 ∨ ⟨m, p⟩ = l.2) := by
  rw [mem_endpoints]
  constructor
  · rintro ⟨l', hl', ho⟩
    obtain ⟨l, hl, hi, hs1, rfl⟩ := mem_blockOf_links.1 hl'
    have hs2 : Same L δ s l.2.inst := hs1.trans (same_of_inner hl hi)
    have hl1 := hs1.lt (h.symm.lt hm)
    have hl2 := hs2.lt (h.symm.lt hm)
    refine ⟨l, hl, hi, ?_⟩
    rcases ho with ho | ho
    · simp only [toBlock, Occurrence.mk.injEq] at ho
      left
      rw [place_inj hm hl1 h hs1 ho.1, ho.2]
    · simp only [toBlock, Occurrence.mk.injEq] at ho
      right
      rw [place_inj hm hl2 h hs2 ho.1, ho.2]
  · rintro ⟨l, hl, hi, ho⟩
    have hs1 : Same L δ s l.1.inst := by
      rcases ho with ho | ho
      · rw [← ho]
        exact h
      · have : Same L δ s l.2.inst := by
          rw [← ho]
          exact h
        exact this.trans (same_of_inner hl hi).symm
    refine ⟨_, mem_blockOf_links.2 ⟨l, hl, hi, hs1, rfl⟩, ?_⟩
    rcases ho with ho | ho
    · exact Or.inl (by simp [toBlock, ← ho])
    · exact Or.inr (by simp [toBlock, ← ho])

/-! #### Each block is accepted by the first stage -/

variable {A C : Symbol → Prop}

/-- Each block of an interaction admissible on `C` is admissible on `A`, when each link of
`δ` that satisfies `L` holds at its first end a literal with a symbol of `A`. With
`L := OnSymbols Ψ' Ψ A δ` this is `Staging.admissible_blockOf`, the paper's Lemma 4.6,
item 1. -/
theorem admissible_blockOf (hδ : δ.Admissible (direct Ψ' Ψ) C)
    (hLA : ∀ l ∈ δ.links, L l → ∃ a, δ.literal (direct Ψ' Ψ) l.1 = some a ∧ A a.symbol)
    {s : Nat} (hs : IsInr δ s) : (blockOf L δ s).Admissible Ψ A where
  nonempty := by
    obtain ⟨i, hi⟩ := hs
    intro h
    have := getElem?_blockOf_place (L := L) ⟨i, hi⟩ (Same.refl s) hi
    rw [h] at this
    cases this
  complementary := by
    intro l' hl'
    obtain ⟨l, hl, hi, hs1, rfl⟩ := mem_blockOf_links.1 hl'
    have hs2 : Same L δ s l.2.inst := hs1.trans (same_of_inner hl hi)
    obtain ⟨a, b, ha, hb, -, hab⟩ := hδ.complementary l hl
    obtain ⟨a', ha', hA⟩ := hLA l hl hi.2.2
    rw [ha] at ha'
    cases ha'
    refine ⟨a, b, ?_, ?_, hA, hab⟩
    · simp only [toBlock]
      rw [literal_blockOf hs hs1]
      exact ha
    · simp only [toBlock]
      rw [literal_blockOf hs hs2]
      exact hb
  disjoint := by
    have hL := (sublist_flatMap (fun l : Link => [l.1, l.2])
      ((List.filter_sublist (p := fun l => sameTest L δ s l.1.inst)).trans
        (List.filter_sublist (p := innerTest L δ) (l := δ.links)))).nodup hδ.disjoint
    have he : (blockOf L δ s).endpoints =
        ((((innerPart L δ).links.filter fun l => sameTest L δ s l.1.inst).flatMap
          fun l => [l.1, l.2]).map (toBlock L δ s)) := by
      simp [Interaction.endpoints, blockOf, List.flatMap_map, List.map_flatMap]
    rw [he]
    refine nodup_map_of_injOn hL ?_
    intro o ho o' ho' heq
    have hmem : ∀ x ∈ (((innerPart L δ).links.filter fun l =>
        sameTest L δ s l.1.inst).flatMap fun l => [l.1, l.2]),
        x.inst < δ.instances.length ∧ Same L δ s x.inst := by
      intro x hx
      obtain ⟨l, hl, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨hl, hst⟩ := List.mem_filter.1 hl
      obtain ⟨hl, hi⟩ := mem_innerPart_links.1 hl
      have hs1 := sameTest_eq_true.1 hst
      have hs2 : Same L δ s l.2.inst := hs1.trans (same_of_inner hl hi)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨hi.1.lt, hs1⟩
      · exact ⟨hi.2.1.lt, hs2⟩
    obtain ⟨h1, h2⟩ := hmem o ho
    obtain ⟨h1', h2'⟩ := hmem o' ho'
    simp only [toBlock, Occurrence.mk.injEq] at heq
    have := place_inj h1 h1' h2 h2' heq.1
    cases o
    cases o'
    simp_all
  connected := by
    intro a ha
    rw [length_blockOf hs] at ha
    obtain ⟨m, -, hmN, hsm, rfl⟩ := getElem?_unitOf ha
    obtain ⟨-, hl, hst⟩ := lead_spec (L := L) hs.lt
    have hsl : Same L δ s (lead L δ s) := hl.symm
    have h0 : place L δ s (lead L δ s) = 0 := by
      rw [place_congr hsl]
      exact place_self_of_starts hst
    rw [← h0]
    exact reaches_blockOf (hsl.symm.trans hsm) hsl

/-- Each block of a solvable interaction is solvable. With `L := OnSymbols Ψ' Ψ A δ` this
is `Staging.solvable_blockOf`, the paper's Lemma 4.6, item 1. -/
theorem solvable_blockOf (hsol : δ.Solvable (direct Ψ' Ψ)) {s : Nat} (hs : IsInr δ s) :
    (blockOf L δ s).Solvable Ψ := by
  obtain ⟨σ, hσ⟩ := hsol
  refine ⟨fun v => σ (renameSlots (fun a => (unitOf L δ s).getD a 0) v),
    solves_of_links hσ fun l' hl' => ?_⟩
  obtain ⟨l, hl, hi, hs1, rfl⟩ := mem_blockOf_links.1 hl'
  have hs2 : Same L δ s l.2.inst := hs1.trans (same_of_inner hl hi)
  refine ⟨l, hl, ?_, ?_⟩
  · exact itemWith_blockOf hs hs1 hi.1.lt σ l.1.pos
  · exact itemWith_blockOf hs hs2 hi.2.1.lt σ l.2.pos

end Units

end ByLinks

/-! ### Units and blocks on the symbols of `A`

Each definition below keeps its own body and is definitionally equal to its counterpart in
`ByLinks` at `L := OnSymbols Ψ' Ψ A δ`; each theorem below with a counterpart there is that
theorem at this predicate. -/

section Units

variable (Ψ' : ι' → Clause Symbol) (Ψ : ι → Clause Symbol) (A : Symbol → Prop)
  (δ : Interaction (ι' ⊕ ι))

/-- A link of `δ` is on `A` when its first end holds a literal with a symbol of `A`. -/
def OnSymbols (l : Link) : Prop := ∃ a, δ.literal (direct Ψ' Ψ) l.1 = some a ∧ A a.symbol

/-- A link of `δ` is inner when it joins two instances of clauses of the first stage on a
symbol of `A`. -/
def Inner (l : Link) : Prop :=
  IsInr δ l.1.inst ∧ IsInr δ l.2.inst ∧ ∃ a, δ.literal (direct Ψ' Ψ) l.1 = some a ∧ A a.symbol

/-- `Inner` as a test. -/
noncomputable def innerTest (l : Link) : Bool :=
  @decide (Inner Ψ' Ψ A δ l) (Classical.propDecidable _)

/-- The inner part of `δ`: its instances, with its inner links only. -/
noncomputable def innerPart : Interaction (ι' ⊕ ι) :=
  ⟨δ.instances, δ.links.filter (innerTest Ψ' Ψ A δ)⟩

/-- Two instances of `δ` are in one unit when inner links join them. -/
def Same (n m : Nat) : Prop := (innerPart Ψ' Ψ A δ).Reaches n m

/-- `Same` as a test. -/
noncomputable def sameTest (n m : Nat) : Bool :=
  @decide (Same Ψ' Ψ A δ n m) (Classical.propDecidable _)

/-- The unit of instance `n`: the instances in one unit with it, in increasing order. -/
noncomputable def unitOf (n : Nat) : List Nat :=
  (List.range δ.instances.length).filter (sameTest Ψ' Ψ A δ n)

/-- The place of instance `m` in the unit of instance `n`: the number of instances of that
unit below `m`. -/
noncomputable def place (n m : Nat) : Nat :=
  ((List.range m).filter (sameTest Ψ' Ψ A δ n)).length

/-- Instance `m` starts its unit: no smaller instance is in its unit. -/
def Starts (m : Nat) : Prop := ∀ m' < m, ¬ Same Ψ' Ψ A δ m' m

/-- `Starts` as a test. -/
noncomputable def startsTest (m : Nat) : Bool :=
  @decide (Starts Ψ' Ψ A δ m) (Classical.propDecidable _)

/-- The instances that start their units, in increasing order: one for each unit. -/
noncomputable def starters : List Nat :=
  (List.range δ.instances.length).filter (startsTest Ψ' Ψ A δ)

/-- The number of the unit that instance `m` starts, among all units. -/
noncomputable def unitIndex (m : Nat) : Nat :=
  ((List.range m).filter (startsTest Ψ' Ψ A δ)).length

/-- The instance that starts the unit of instance `n`. -/
noncomputable def lead (n : Nat) : Nat := (unitOf Ψ' Ψ A δ n)[0]?.getD n

/-- Where an occurrence of `δ` goes in the block of instance `s`: to its instance's place. -/
noncomputable def toBlock (s : Nat) (o : Occurrence) : Occurrence :=
  ⟨place Ψ' Ψ A δ s o.inst, o.pos⟩

/-- The block of instance `s`, as an interaction over the first-stage programme: the
instances of its unit, numbered by their places, with the inner links between them. -/
noncomputable def blockOf (s : Nat) : Interaction ι where
  instances := (unitOf Ψ' Ψ A δ s).filterMap (inrLabel δ)
  links := ((innerPart Ψ' Ψ A δ).links.filter fun l => sameTest Ψ' Ψ A δ s l.1.inst).map
    fun l => (toBlock Ψ' Ψ A δ s l.1, toBlock Ψ' Ψ A δ s l.2)

variable {Ψ' Ψ A δ}

theorem innerTest_eq_true {l : Link} : innerTest Ψ' Ψ A δ l = true ↔ Inner Ψ' Ψ A δ l :=
  ByLinks.innerTest_eq_true (L := OnSymbols Ψ' Ψ A δ) (δ := δ)

theorem sameTest_eq_true {n m : Nat} : sameTest Ψ' Ψ A δ n m = true ↔ Same Ψ' Ψ A δ n m :=
  ByLinks.sameTest_eq_true (L := OnSymbols Ψ' Ψ A δ) (δ := δ)

theorem startsTest_eq_true {m : Nat} : startsTest Ψ' Ψ A δ m = true ↔ Starts Ψ' Ψ A δ m :=
  ByLinks.startsTest_eq_true (L := OnSymbols Ψ' Ψ A δ) (δ := δ)

theorem mem_innerPart_links {l : Link} :
    l ∈ (innerPart Ψ' Ψ A δ).links ↔ l ∈ δ.links ∧ Inner Ψ' Ψ A δ l :=
  ByLinks.mem_innerPart_links (L := OnSymbols Ψ' Ψ A δ) (δ := δ)

theorem Same.refl (n : Nat) : Same Ψ' Ψ A δ n n :=
  ByLinks.Same.refl (L := OnSymbols Ψ' Ψ A δ) (δ := δ) n

theorem Same.symm {n m : Nat} (h : Same Ψ' Ψ A δ n m) : Same Ψ' Ψ A δ m n :=
  ByLinks.Same.symm (L := OnSymbols Ψ' Ψ A δ) (δ := δ) h

theorem Same.trans {n m k : Nat} (h : Same Ψ' Ψ A δ n m) (h' : Same Ψ' Ψ A δ m k) :
    Same Ψ' Ψ A δ n k :=
  ByLinks.Same.trans (L := OnSymbols Ψ' Ψ A δ) (δ := δ) h h'

/-- The two ends of an inner link are in one unit. -/
theorem same_of_inner {l : Link} (hl : l ∈ δ.links) (hi : Inner Ψ' Ψ A δ l) :
    Same Ψ' Ψ A δ l.1.inst l.2.inst :=
  ByLinks.same_of_inner (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hl hi

/-- An instance in one unit with another is that instance, or both are instances of the
first stage. -/
theorem Same.eq_or_inr {n m : Nat} (h : Same Ψ' Ψ A δ n m) :
    m = n ∨ (IsInr δ n ∧ IsInr δ m) :=
  ByLinks.Same.eq_or_inr (L := OnSymbols Ψ' Ψ A δ) (δ := δ) h

theorem IsInr.of_same {s m : Nat} (hs : IsInr δ s) (h : Same Ψ' Ψ A δ s m) : IsInr δ m :=
  ByLinks.IsInr.of_same (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hs h

theorem Same.lt {n m : Nat} (h : Same Ψ' Ψ A δ n m) (hn : n < δ.instances.length) :
    m < δ.instances.length :=
  ByLinks.Same.lt (L := OnSymbols Ψ' Ψ A δ) (δ := δ) h hn

/-- An instance of the rest is a unit on its own. -/
theorem same_inl_iff {n m : Nat} {j : ι'} (h : δ.instances[n]? = some (.inl j)) :
    Same Ψ' Ψ A δ n m ↔ m = n :=
  ByLinks.same_inl_iff (L := OnSymbols Ψ' Ψ A δ) (δ := δ) h

theorem mem_unitOf {n m : Nat} :
    m ∈ unitOf Ψ' Ψ A δ n ↔ m < δ.instances.length ∧ Same Ψ' Ψ A δ n m :=
  ByLinks.mem_unitOf (L := OnSymbols Ψ' Ψ A δ) (δ := δ)

theorem getElem?_unitOf_place {n m : Nat} (hm : m < δ.instances.length)
    (h : Same Ψ' Ψ A δ n m) : (unitOf Ψ' Ψ A δ n)[place Ψ' Ψ A δ n m]? = some m :=
  ByLinks.getElem?_unitOf_place (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hm h

theorem place_getElem_unitOf {n a : Nat} (ha : a < (unitOf Ψ' Ψ A δ n).length) :
    place Ψ' Ψ A δ n (unitOf Ψ' Ψ A δ n)[a] = a :=
  ByLinks.place_getElem_unitOf (L := OnSymbols Ψ' Ψ A δ) (δ := δ) ha

theorem place_lt_length {n m : Nat} (hm : m < δ.instances.length) (h : Same Ψ' Ψ A δ n m) :
    place Ψ' Ψ A δ n m < (unitOf Ψ' Ψ A δ n).length :=
  ByLinks.place_lt_length (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hm h

theorem place_inj {n m m' : Nat} (hm : m < δ.instances.length) (hm' : m' < δ.instances.length)
    (h : Same Ψ' Ψ A δ n m) (h' : Same Ψ' Ψ A δ n m')
    (he : place Ψ' Ψ A δ n m = place Ψ' Ψ A δ n m') : m = m' :=
  ByLinks.place_inj (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hm hm' h h' he

/-- The place in a unit of its member at a place. -/
theorem getElem?_unitOf {n a : Nat} (ha : a < (unitOf Ψ' Ψ A δ n).length) :
    ∃ m, (unitOf Ψ' Ψ A δ n)[a]? = some m ∧ m < δ.instances.length ∧ Same Ψ' Ψ A δ n m ∧
      place Ψ' Ψ A δ n m = a :=
  ByLinks.getElem?_unitOf (L := OnSymbols Ψ' Ψ A δ) (δ := δ) ha

theorem sameTest_congr {n n' : Nat} (h : Same Ψ' Ψ A δ n n') :
    sameTest Ψ' Ψ A δ n = sameTest Ψ' Ψ A δ n' :=
  ByLinks.sameTest_congr (L := OnSymbols Ψ' Ψ A δ) (δ := δ) h

theorem unitOf_congr {n n' : Nat} (h : Same Ψ' Ψ A δ n n') :
    unitOf Ψ' Ψ A δ n = unitOf Ψ' Ψ A δ n' :=
  ByLinks.unitOf_congr (L := OnSymbols Ψ' Ψ A δ) (δ := δ) h

theorem place_congr {n n' : Nat} (h : Same Ψ' Ψ A δ n n') :
    place Ψ' Ψ A δ n = place Ψ' Ψ A δ n' :=
  ByLinks.place_congr (L := OnSymbols Ψ' Ψ A δ) (δ := δ) h

/-! #### Starters -/

theorem starts_of_place {s : Nat} (h0 : place Ψ' Ψ A δ s s = 0) : Starts Ψ' Ψ A δ s :=
  ByLinks.starts_of_place (L := OnSymbols Ψ' Ψ A δ) (δ := δ) h0

theorem place_self_of_starts {s : Nat} (h : Starts Ψ' Ψ A δ s) : place Ψ' Ψ A δ s s = 0 :=
  ByLinks.place_self_of_starts (L := OnSymbols Ψ' Ψ A δ) (δ := δ) h

theorem lead_spec {n : Nat} (hn : n < δ.instances.length) :
    lead Ψ' Ψ A δ n < δ.instances.length ∧ Same Ψ' Ψ A δ (lead Ψ' Ψ A δ n) n ∧
      Starts Ψ' Ψ A δ (lead Ψ' Ψ A δ n) :=
  ByLinks.lead_spec (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hn

/-- The starter of a unit leads each of its instances. -/
theorem lead_eq_of_starts {s n : Nat} (hs : Starts Ψ' Ψ A δ s) (h : Same Ψ' Ψ A δ s n)
    (hn : n < δ.instances.length) : lead Ψ' Ψ A δ n = s :=
  ByLinks.lead_eq_of_starts (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hs h hn

theorem lead_congr {n n' : Nat} (hn : n < δ.instances.length) (h : Same Ψ' Ψ A δ n n') :
    lead Ψ' Ψ A δ n' = lead Ψ' Ψ A δ n :=
  ByLinks.lead_congr (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hn h

theorem starts_inl {n : Nat} {j : ι'} (h : δ.instances[n]? = some (.inl j)) :
    Starts Ψ' Ψ A δ n :=
  ByLinks.starts_inl (L := OnSymbols Ψ' Ψ A δ) (δ := δ) h

theorem lead_inl {n : Nat} {j : ι'} (h : δ.instances[n]? = some (.inl j)) :
    lead Ψ' Ψ A δ n = n :=
  ByLinks.lead_inl (L := OnSymbols Ψ' Ψ A δ) (δ := δ) h

/-- The places of a unit of an instance of the rest: only `0`. -/
theorem lt_length_unitOf_inl {n a : Nat} {j : ι'} (h : δ.instances[n]? = some (.inl j)) :
    a < (unitOf Ψ' Ψ A δ n).length ↔ a = 0 :=
  ByLinks.lt_length_unitOf_inl (L := OnSymbols Ψ' Ψ A δ) (δ := δ) h

theorem mem_starters {s : Nat} :
    s ∈ starters Ψ' Ψ A δ ↔ s < δ.instances.length ∧ Starts Ψ' Ψ A δ s :=
  ByLinks.mem_starters (L := OnSymbols Ψ' Ψ A δ) (δ := δ)

theorem getElem?_starters {s : Nat} (hs : s < δ.instances.length) (h : Starts Ψ' Ψ A δ s) :
    (starters Ψ' Ψ A δ)[unitIndex Ψ' Ψ A δ s]? = some s :=
  ByLinks.getElem?_starters (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hs h

theorem getElem?_starters_of_lt {u : Nat} (hu : u < (starters Ψ' Ψ A δ).length) :
    ∃ s, (starters Ψ' Ψ A δ)[u]? = some s ∧ s < δ.instances.length ∧ Starts Ψ' Ψ A δ s ∧
      unitIndex Ψ' Ψ A δ s = u :=
  ByLinks.getElem?_starters_of_lt (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hu

theorem unitIndex_lt {s : Nat} (hs : s < δ.instances.length) (h : Starts Ψ' Ψ A δ s) :
    unitIndex Ψ' Ψ A δ s < (starters Ψ' Ψ A δ).length :=
  ByLinks.unitIndex_lt (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hs h

theorem starts_zero : Starts Ψ' Ψ A δ 0 := ByLinks.starts_zero (L := OnSymbols Ψ' Ψ A δ) (δ := δ)

theorem unitIndex_zero : unitIndex Ψ' Ψ A δ 0 = 0 :=
  ByLinks.unitIndex_zero (L := OnSymbols Ψ' Ψ A δ) (δ := δ)

theorem lead_zero (h : 0 < δ.instances.length) : lead Ψ' Ψ A δ 0 = 0 :=
  ByLinks.lead_zero (L := OnSymbols Ψ' Ψ A δ) (δ := δ) h

/-! #### The block of an instance -/

theorem getElem?_blockOf {s : Nat} (hs : IsInr δ s) (a : Nat) :
    (blockOf Ψ' Ψ A δ s).instances[a]? = (unitOf Ψ' Ψ A δ s)[a]?.bind (inrLabel δ) :=
  ByLinks.getElem?_blockOf (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hs a

theorem length_blockOf {s : Nat} (hs : IsInr δ s) :
    (blockOf Ψ' Ψ A δ s).instances.length = (unitOf Ψ' Ψ A δ s).length :=
  ByLinks.length_blockOf (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hs

theorem getElem?_blockOf_place {s m : Nat} {i : ι} (hs : IsInr δ s) (h : Same Ψ' Ψ A δ s m)
    (hi : δ.instances[m]? = some (.inr i)) :
    (blockOf Ψ' Ψ A δ s).instances[place Ψ' Ψ A δ s m]? = some i :=
  ByLinks.getElem?_blockOf_place (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hs h hi

theorem mem_blockOf_links {s : Nat} {l' : Link} :
    l' ∈ (blockOf Ψ' Ψ A δ s).links ↔ ∃ l ∈ δ.links, Inner Ψ' Ψ A δ l ∧
      Same Ψ' Ψ A δ s l.1.inst ∧ l' = (toBlock Ψ' Ψ A δ s l.1, toBlock Ψ' Ψ A δ s l.2) :=
  ByLinks.mem_blockOf_links (L := OnSymbols Ψ' Ψ A δ) (δ := δ)

theorem item_blockOf {s m : Nat} (hs : IsInr δ s) (h : Same Ψ' Ψ A δ s m) (p : Nat) :
    (blockOf Ψ' Ψ A δ s).item Ψ ⟨place Ψ' Ψ A δ s m, p⟩ = δ.item (direct Ψ' Ψ) ⟨m, p⟩ :=
  ByLinks.item_blockOf (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hs h p

theorem literal_blockOf {s m : Nat} (hs : IsInr δ s) (h : Same Ψ' Ψ A δ s m) (p : Nat) :
    (blockOf Ψ' Ψ A δ s).literal Ψ ⟨place Ψ' Ψ A δ s m, p⟩ =
      δ.literal (direct Ψ' Ψ) ⟨m, p⟩ :=
  ByLinks.literal_blockOf (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hs h p

/-- An occurrence of `δ` at an instance of the block shows in the block what it shows in
`δ`, under the substitution that renames each place of the block to its instance. -/
theorem itemWith_blockOf {s m : Nat} (hs : IsInr δ s) (h : Same Ψ' Ψ A δ s m)
    (hm : m < δ.instances.length) (σ : Nat → Term Symbol) (p : Nat) :
    (blockOf Ψ' Ψ A δ s).itemWith Ψ
        (fun v => σ (renameSlots (fun a => (unitOf Ψ' Ψ A δ s).getD a 0) v))
        ⟨place Ψ' Ψ A δ s m, p⟩ =
      δ.itemWith (direct Ψ' Ψ) σ ⟨m, p⟩ :=
  ByLinks.itemWith_blockOf (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hs h hm σ p

/-- In an admissible interaction, a path of inner links from an instance of a block stays
in the block, and is a path of the block. -/
theorem reaches_blockOf {s m₁ m₂ : Nat} (h : (innerPart Ψ' Ψ A δ).Reaches m₁ m₂)
    (h₁ : Same Ψ' Ψ A δ s m₁) :
    (blockOf Ψ' Ψ A δ s).Reaches (place Ψ' Ψ A δ s m₁) (place Ψ' Ψ A δ s m₂) :=
  ByLinks.reaches_blockOf (L := OnSymbols Ψ' Ψ A δ) (δ := δ) h h₁

/-- The links at an occurrence of a block are inner links of `δ` at its instance. -/
theorem mem_endpoints_blockOf {s m p : Nat} (hm : m < δ.instances.length)
    (h : Same Ψ' Ψ A δ s m) :
    (⟨place Ψ' Ψ A δ s m, p⟩ : Occurrence) ∈ (blockOf Ψ' Ψ A δ s).endpoints ↔
      ∃ l ∈ δ.links, Inner Ψ' Ψ A δ l ∧ ((⟨m, p⟩ : Occurrence) = l.1 ∨ ⟨m, p⟩ = l.2) :=
  ByLinks.mem_endpoints_blockOf (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hm h

/-! #### Each block is accepted by the first stage -/

/-- The literal at an occurrence of the direct programme: a literal of the rest at an
instance of the rest, or a literal of the first stage at an instance of the first stage. -/
theorem literal_direct_eq_some {o : Occurrence} {a : Literal Symbol} :
    δ.literal (direct Ψ' Ψ) o = some a ↔
      (∃ j, δ.instances[o.inst]? = some (.inl j) ∧ (Ψ' j)[o.pos]? = some (.literal a)) ∨
      ∃ i, δ.instances[o.inst]? = some (.inr i) ∧ (Ψ i)[o.pos]? = some (.literal a) := by
  rw [literal_eq_some, item_eq_some]
  constructor
  · rintro ⟨x, hx, hp⟩
    cases x with
    | inl j => exact Or.inl ⟨j, hx, hp⟩
    | inr i => exact Or.inr ⟨i, hx, hp⟩
  · rintro (⟨j, hx, hp⟩ | ⟨i, hx, hp⟩)
    · exact ⟨_, hx, hp⟩
    · exact ⟨_, hx, hp⟩

/-- A link at an instance of the first stage, on a symbol of `A`, whose other end is not a
literal of the rest with that symbol, is inner. -/
theorem inner_of_link {C : Symbol → Prop} (hδ : δ.Admissible (direct Ψ' Ψ) C) {l : Link}
    (hl : l ∈ δ.links) {o : Occurrence} (ho : o = l.1 ∨ o = l.2) (hinr : IsInr δ o.inst)
    {a : Literal Symbol} (ha : δ.literal (direct Ψ' Ψ) o = some a) (hA : A a.symbol)
    (hother : ∀ o' b j, (o' = l.1 ∨ o' = l.2) → δ.instances[o'.inst]? = some (.inl j) →
      (Ψ' j)[o'.pos]? = some (.literal b) → b.symbol = a.symbol → False) :
    Inner Ψ' Ψ A δ l := by
  obtain ⟨a₁, a₂, h₁, h₂, -, hc⟩ := hδ.complementary l hl
  have hsym : a₁.symbol = a.symbol ∧ a₂.symbol = a.symbol := by
    rcases ho with rfl | rfl
    · rw [h₁] at ha
      cases ha
      exact ⟨rfl, hc.2.1.symm⟩
    · rw [h₂] at ha
      cases ha
      exact ⟨hc.2.1, rfl⟩
  have hend : ∀ (o' : Occurrence) (b : Literal Symbol), (o' = l.1 ∨ o' = l.2) →
      δ.literal (direct Ψ' Ψ) o' = some b → b.symbol = a.symbol → IsInr δ o'.inst := by
    intro o' b ho' hb hbs
    rcases literal_direct_eq_some.1 hb with ⟨j, hj, hp⟩ | ⟨i, hi, -⟩
    · exact (hother o' b j ho' hj hp hbs).elim
    · exact ⟨i, hi⟩
  exact ⟨hend _ _ (Or.inl rfl) h₁ hsym.1, hend _ _ (Or.inr rfl) h₂ hsym.2, a₁, h₁,
    hsym.1 ▸ hA⟩

variable {C : Symbol → Prop}

/-- Each block of an interaction admissible on `C ⊇ A` is admissible on `A`. -/
theorem admissible_blockOf (hδ : δ.Admissible (direct Ψ' Ψ) C) {s : Nat} (hs : IsInr δ s) :
    (blockOf Ψ' Ψ A δ s).Admissible Ψ A :=
  ByLinks.admissible_blockOf (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hδ (fun _ _ h => h) hs

/-- Each block of a solvable interaction is solvable. -/
theorem solvable_blockOf (hsol : δ.Solvable (direct Ψ' Ψ)) {s : Nat} (hs : IsInr δ s) :
    (blockOf Ψ' Ψ A δ s).Solvable Ψ :=
  ByLinks.solvable_blockOf (L := OnSymbols Ψ' Ψ A δ) (δ := δ) hsol hs

/-- The occurrence of the block where a linked occurrence of `δ` goes is linked in the
block, when the link is inner. -/
private theorem complete_blockOf_of {c : Completion}
    (hδ : δ.Admissible (direct Ψ' Ψ) C) (hc : δ.Complete (direct Ψ' Ψ) C c) {s : Nat}
    (hs : IsInr δ s)
    (hreq : ∀ (o : Occurrence) (a : Literal Symbol), δ.literal (direct Ψ' Ψ) o = some a →
      IsInr δ o.inst → c.Requires Ψ A a → c.Requires (direct Ψ' Ψ) C a ∧ A a.symbol ∧
        ∀ l ∈ δ.links, (o = l.1 ∨ o = l.2) → ∀ o' b j, (o' = l.1 ∨ o' = l.2) →
          δ.instances[o'.inst]? = some (.inl j) → (Ψ' j)[o'.pos]? = some (.literal b) →
            b.symbol = a.symbol → False) :
    (blockOf Ψ' Ψ A δ s).Complete Ψ A c := by
  intro o a ho hr
  obtain ⟨b, p⟩ := o
  have hb := inst_lt_of_literal_eq_some ho
  rw [length_blockOf hs] at hb
  obtain ⟨m, -, hmN, hsm, rfl⟩ := getElem?_unitOf hb
  rw [literal_blockOf hs hsm] at ho
  have hinr := hs.of_same hsm
  obtain ⟨hreq', hA, hother⟩ := hreq _ a ho hinr hr
  obtain ⟨l, hl, hol⟩ := mem_endpoints.1 (hc _ a ho hreq')
  have hi := inner_of_link hδ hl hol hinr ho hA (hother l hl hol)
  exact (mem_endpoints_blockOf hmN hsm).2 ⟨l, hl, hi, hol⟩

/-- Under closure, each block is complete on `A` when no literal of the rest has a symbol
of `A` (`Private`). -/
theorem complete_blockOf_closed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A)
    (hδ : δ.Admissible (direct Ψ' Ψ) C) (hc : δ.Complete (direct Ψ' Ψ) C .closed) {s : Nat}
    (hs : IsInr δ s) : (blockOf Ψ' Ψ A δ s).Complete Ψ A .closed := by
  refine complete_blockOf_of hδ hc hs fun o a _ _ hr => ⟨hAC _ hr, hr, ?_⟩
  intro l _ _ o' b j _ _ hp hbs
  exact hpriv j o'.pos b hp (hbs ▸ hr)

/-- Under structural maximality, each block is complete on `A` under the condition (Sep)
restricted to `A` (`Separated`): no literal of the first stage with a symbol of `A` is
complementary both to a literal of the first stage and to a literal of the rest. -/
theorem complete_blockOf_maximal (hAC : ∀ x, A x → C x) (hsep : Separated Ψ' Ψ A)
    (hδ : δ.Admissible (direct Ψ' Ψ) C) (hc : δ.Complete (direct Ψ' Ψ) C .maximal) {s : Nat}
    (hs : IsInr δ s) : (blockOf Ψ' Ψ A δ s).Complete Ψ A .maximal := by
  refine complete_blockOf_of hδ hc hs fun o a ho hinr hr => ?_
  obtain ⟨hA, i', k', b', hb', hab'⟩ := hr
  obtain ⟨i, hi, hp⟩ : ∃ i, δ.instances[o.inst]? = some (.inr i) ∧
      (Ψ i)[o.pos]? = some (.literal a) := by
    rcases literal_direct_eq_some.1 ho with ⟨j, hj, -⟩ | h
    · obtain ⟨i, hi⟩ := hinr
      rw [hj] at hi
      cases hi
    · exact h
  refine ⟨⟨hAC _ hA, .inr i', k', b', hb', hab'⟩, hA, ?_⟩
  intro l hl hol o' b j ho' hj hpb hbs
  -- the other end holds a literal of the rest complementary to `a`
  obtain ⟨a₁, a₂, h₁, h₂, -, hc₁₂⟩ := hδ.complementary l hl
  have hpart : HasPartner Ψ' a := by
    have hob : δ.literal (direct Ψ' Ψ) o' = some b :=
      literal_direct_eq_some.2 (Or.inl ⟨j, hj, hpb⟩)
    rcases hol with rfl | rfl <;> rcases ho' with rfl | rfl
    · rw [hj] at hi
      cases hi
    · rw [ho] at h₁
      rw [hob] at h₂
      cases h₁
      cases h₂
      exact ⟨j, _, b, hpb, hc₁₂⟩
    · rw [ho] at h₂
      rw [hob] at h₁
      cases h₁
      cases h₂
      exact ⟨j, _, b, hpb, hc₁₂.symm⟩
    · rw [hj] at hi
      cases hi
  exact hsep i o.pos a hp hA ⟨i', k', b', hb', hab'⟩ hpart

end Units

end Staging

end TranscendentalSyntax
