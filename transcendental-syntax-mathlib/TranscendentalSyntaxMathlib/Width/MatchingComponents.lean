import TranscendentalSyntax.Execution.Restriction
import TranscendentalSyntax.Interactions.Connectivity
import TranscendentalSyntax.Interactions.Transfer
import TranscendentalSyntaxMathlib.Width.Matchings

/-!
# The connected components of a matching

Section 7 of Paper IV (Resources) at main 1bc4e5e9 opens with the matchings of a programme `P` on
a set of symbols `R`: a matching "need be neither connected nor complete", and hypothesis (H) says
that every matching is solvable. Proposition 7.4 "Low cycle rank" (RES-074) at main 1bc4e5e9 and
the proof of Proposition "Route flows"(3) (RES-130, being placed in Paper IV Section 7.9, *Two
positions per index*) read (H) on connected matchings only. This module proves the first step of
both, that this is no loss: a matching splits into its connected components, and it is solvable
exactly when each of them is.

* **Solving the links of a set of instances** (`SolvesOn`): a substitution solves the equation of
  each link whose first end lies at an instance of a set `S`.
* **Gluing** (`solvable_of_components`): if, for each instance `n`, the links of the instances
  that `n` reaches have a solution, the whole matching has one. The variables of the instances of
  one component are those of no other instance, so a solution chosen for each component, as a
  function of the component alone (`solutionOn`), glues (`glued`).
* **The components are the core's restrictions** (`Interaction.restrict`, in
  `Execution/Restriction.lean`: the instances in a set `S`, renumbered by their rank, and the
  links with both ends in `S`). The restriction of a matching to any set is a matching
  (`IsMatching.restrict`). When every link that leaves `S` ends in `S`, its equations are solvable
  exactly when the links of `S` are (`restrict_solvable_iff_solvesOn`). The restriction to the
  instances that `v` reaches is connected (`connected_restrict_reaches`): it is the connected
  component of `v`.
* **A matching is solvable exactly when its connected components are**
  (`solvable_iff_restrict_reaches`, with no hypothesis on the ends of the links), and so **(H)
  holds exactly when every connected matching is solvable** (`satisfiesH_iff_connected`).
* **The matching of a set of instances, numbered in the kept list** (`restrict`): the instances
  in `S`, numbered in increasing order (`kept`), and the links whose first end is in `S`, with
  each end renumbered by the place of its instance in that list (`renumber`). Its literals are
  those of `Γ` (`literal_restrict`). Off the sets closed under links it is another operation: on
  a link from instance `0` to instance `1` with only `0` in `S`, it keeps the link, with an end at
  no instance, where the core's restriction drops it. **It is the core's restriction** when the
  ends of the links are instances and every link that leaves `S` ends in `S`
  (`restrict_eq_restrict`, from `kept_eq_positions` and `renumber_eq_rank`). Through this
  agreement, the facts above give that it is a matching when `Γ` is and `S` is closed under links
  (`isMatching_restrict`), that its equations are solvable exactly when the links of `S` are
  (`restrict_solvable_iff`), and that a matching is solvable exactly when these matchings of its
  components are (`solvable_iff_components`). The matching of the instances that `v` reaches is
  connected (`connected_restrict`), also when links end at no instance.

Uses, from the core: `Interaction` with `instances`, `links`, `endpoints`, `item`, `literal`,
`argument`, `equations`, `Solvable`, `Adjacent`, `Reaches`, `Reaches.single`, `Reaches.trans`,
`Reaches.symm`, `Reaches.closed`, `argument_eq_some`, `inst_lt_of_argument_eq_some`,
`inst_lt_of_literal_eq_some`, `solves_equations_iff`; `Occurrence.relabel`; `slot`, `unslot`,
`unslot_slot`, `renameSlots`, `renameSlots_slot`; `Term.subst_rename`; and from
`Execution/Restriction.lean`: `positions`, `rank`, `rank_lt_length`, `getElem?_positions_rank`,
`getElem?_filterMap_of_isSome`, `length_filterMap_of_isSome`, `Interaction.restrict`,
`Interaction.restrict_length`, `Interaction.exists_rank_eq_of_lt_restrict`,
`Interaction.mem_restrict_links`, `Interaction.argument_restrict`,
`Interaction.restrict_complementary`, `Interaction.restrict_disjoint`,
`Interaction.restrict_solvable`, `Interaction.LinkClosed`, `Interaction.Reaches.restrict`. From
Lean's library and Mathlib: `List.idxOf`, `List.getElem_idxOf`, `List.idxOf_lt_length_of_mem`,
`List.Nodup.idxOf_getElem`, `List.filter_congr`, `List.map_congr_left`. From this package:
`Width/Matchings.lean` (`IsMatching`, `Connected`, `SatisfiesH`, `IsMatching.partners`,
`IsMatching.disjoint`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax FiniteUnification

universe u v w
variable {ι : Type u} {Symbol : Type v}

/-! ## Lists whose members all map to a value

The core's facts of the same name, in `Execution/Restriction.lean`. -/

theorem getElem?_filterMap_of_isSome {α : Type v} {β : Type w} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → ∀ k : Nat, (l.filterMap f)[k]? = l[k]?.bind f :=
  TranscendentalSyntax.getElem?_filterMap_of_isSome

theorem length_filterMap_of_isSome {α : Type v} {β : Type w} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → (l.filterMap f).length = l.length :=
  TranscendentalSyntax.length_filterMap_of_isSome

/-! ## Solving the links of a set of instances -/

/-- The substitution `σ` solves the equation of each link of `Γ` whose first end lies at an
instance of `S`. -/
def SolvesOn (P : ι → Clause Symbol) (Γ : TranscendentalSyntax.Interaction ι) (S : Nat → Prop)
    (σ : Nat → Term Symbol) : Prop :=
  ∀ l ∈ Γ.links, S l.1.inst → ∀ s t, Γ.argument P l.1 = some s → Γ.argument P l.2 = some t →
    s.subst σ = t.subst σ

/-- Adjacent instances reach the same instances: they lie in one component. -/
theorem reaches_eq_of_adjacent {Γ : TranscendentalSyntax.Interaction ι} {a b : Nat}
    (h : Γ.Adjacent a b) : Γ.Reaches a = Γ.Reaches b :=
  funext fun _ => propext ⟨fun h' => (Interaction.Reaches.single h).symm.trans h',
    fun h' => (Interaction.Reaches.single h).trans h'⟩

/-- Each link joins two instances of one component. -/
theorem reaches_link_iff {Γ : TranscendentalSyntax.Interaction ι} (v : Nat) {l : Link}
    (hl : l ∈ Γ.links) : Γ.Reaches v l.1.inst ↔ Γ.Reaches v l.2.inst :=
  ⟨fun h => h.trans (.single ⟨l, hl, Or.inl ⟨rfl, rfl⟩⟩),
    fun h => h.trans (.single ⟨l, hl, Or.inr ⟨rfl, rfl⟩⟩)⟩

open Classical in
/-- A solution of the links of the instances of `S`, when there is one. It depends on `S` alone. -/
noncomputable def solutionOn (P : ι → Clause Symbol) (Γ : TranscendentalSyntax.Interaction ι)
    (S : Nat → Prop) : Nat → Term Symbol :=
  if h : ∃ σ, SolvesOn P Γ S σ then Classical.choose h else Term.var

theorem solutionOn_spec {P : ι → Clause Symbol} {Γ : TranscendentalSyntax.Interaction ι}
    {S : Nat → Prop} (h : ∃ σ, SolvesOn P Γ S σ) : SolvesOn P Γ S (solutionOn P Γ S) := by
  unfold solutionOn
  split
  · exact Classical.choose_spec ‹_›
  · contradiction

/-- The glued substitution: the variables of the instance `n` take the values of the solution
chosen for the instances that `n` reaches. -/
noncomputable def glued (P : ι → Clause Symbol) (Γ : TranscendentalSyntax.Interaction ι) :
    Nat → Term Symbol := fun z =>
  match unslot z with
  | some (n, _) => solutionOn P Γ (Γ.Reaches n) z
  | none => .var z

theorem glued_slot (P : ι → Clause Symbol) (Γ : TranscendentalSyntax.Interaction ι) (n y : Nat) :
    glued P Γ (slot n y) = solutionOn P Γ (Γ.Reaches n) (slot n y) := by
  simp [glued]

/-- **Solutions of the components glue**: if, for each instance `n`, the links of the instances
that `n` reaches have a solution, the interaction is solvable. -/
theorem solvable_of_components {P : ι → Clause Symbol} {Γ : TranscendentalSyntax.Interaction ι}
    (h : ∀ n < Γ.instances.length, ∃ σ, SolvesOn P Γ (Γ.Reaches n) σ) : Γ.Solvable P := by
  refine ⟨glued P Γ, Interaction.solves_equations_iff.2 fun l hl s t hs ht => ?_⟩
  have hn := Interaction.inst_lt_of_argument_eq_some hs
  have hspec := solutionOn_spec (h _ hn) l hl (.refl _) s t hs ht
  obtain ⟨a, -, rfl⟩ := Interaction.argument_eq_some.mp hs
  obtain ⟨b, -, rfl⟩ := Interaction.argument_eq_some.mp ht
  have hadj : Γ.Adjacent l.1.inst l.2.inst := ⟨l, hl, Or.inl ⟨rfl, rfl⟩⟩
  rw [Term.subst_rename, Term.subst_rename] at hspec ⊢
  simp only [glued_slot]
  rw [← reaches_eq_of_adjacent hadj]
  exact hspec

/-! ## The components, by the core's restriction -/

section Components

variable {P : ι → Clause Symbol} {Γ : TranscendentalSyntax.Interaction ι}

/-- **The restriction of a matching is a matching**, for any set `S` of instances: its links are
links of `Γ` with both ends in `S`, renumbered (the core's `Interaction.restrict`). -/
theorem IsMatching.restrict {R : Symbol → Prop} (hΓ : IsMatching P R Γ) (S : Nat → Prop)
    [DecidablePred S] : IsMatching P R (Γ.restrict S) :=
  ⟨Interaction.restrict_complementary hΓ.partners, Interaction.restrict_disjoint hΓ.disjoint⟩

variable {S : Nat → Prop} [DecidablePred S]

/-- A solution of the restriction to `S` gives one of the links of `S`, when every link that
leaves `S` ends in `S`. -/
theorem solvesOn_of_solves_restrict (hS : ∀ l ∈ Γ.links, S l.1.inst → S l.2.inst)
    {σ : Nat → Term Symbol} (h : Solves ((Γ.restrict S).equations P) σ) :
    SolvesOn P Γ S fun z => σ (renameSlots (rank S) z) := by
  intro l hl hSl s t hs ht
  obtain ⟨a, ha, rfl⟩ := Interaction.argument_eq_some.mp hs
  obtain ⟨b, hb, rfl⟩ := Interaction.argument_eq_some.mp ht
  have hl' : (l.1.relabel (rank S), l.2.relabel (rank S)) ∈ (Γ.restrict S).links :=
    Interaction.mem_restrict_links.mpr ⟨l, hl, hSl, hS l hl hSl, rfl⟩
  have he := Interaction.solves_equations_iff.1 h _ hl' _ _
    (by rw [Interaction.argument_restrict P hSl, ha]; rfl)
    (by rw [Interaction.argument_restrict P (hS l hl hSl), hb]; rfl)
  simp only [Term.subst_rename, renameSlots_slot] at he ⊢
  exact he

/-- A solution of the links of `S` gives one of the restriction to `S`: the variable `x` of
instance `rank S n` takes the value that it gives the variable `x` of instance `n`. -/
theorem solvable_restrict_of_solvesOn {σ : Nat → Term Symbol} (h : SolvesOn P Γ S σ) :
    (Γ.restrict S).Solvable P := by
  let g : Nat → Nat := fun k => ((positions S Γ.instances.length)[k]?).getD 0
  have key : ∀ (o : Occurrence) (a : Literal Symbol), S o.inst → Γ.literal P o = some a →
      (a.arg.rename (slot (rank S o.inst))).subst (fun z => σ (renameSlots g z)) =
        (a.arg.rename (slot o.inst)).subst σ := by
    intro o a hS ha
    have hg : g (rank S o.inst) = o.inst := by
      simp only [g, getElem?_positions_rank (Interaction.inst_lt_of_literal_eq_some ha) hS,
        Option.getD_some]
    rw [Term.subst_rename, Term.subst_rename]
    simp only [renameSlots_slot, hg]
  refine ⟨fun z => σ (renameSlots g z),
    Interaction.solves_equations_iff.2 fun l' hl' s t hs ht => ?_⟩
  obtain ⟨l, hl, hS₁, hS₂, rfl⟩ := Interaction.mem_restrict_links.1 hl'
  rw [Interaction.argument_restrict P hS₁] at hs
  rw [Interaction.argument_restrict P hS₂] at ht
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hs
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ht
  rw [key _ _ hS₁ ha, key _ _ hS₂ hb]
  exact h l hl hS₁ _ _ (by rw [Interaction.argument, ha]; rfl)
    (by rw [Interaction.argument, hb]; rfl)

/-- **The restriction to `S` is solvable exactly when the links of `S` are**, when every link
that leaves `S` ends in `S`. -/
theorem restrict_solvable_iff_solvesOn (hS : ∀ l ∈ Γ.links, S l.1.inst → S l.2.inst) :
    (Γ.restrict S).Solvable P ↔ ∃ σ, SolvesOn P Γ S σ :=
  ⟨fun ⟨_, h⟩ => ⟨_, solvesOn_of_solves_restrict hS h⟩,
    fun ⟨_, h⟩ => solvable_restrict_of_solvesOn h⟩

/-- **The restriction to the instances that `v` reaches is connected**: it is the connected
component of `v`. -/
theorem connected_restrict_reaches {v : Nat} [DecidablePred (Γ.Reaches v)]
    (hv : v < Γ.instances.length) : Connected (Γ.restrict (Γ.Reaches v)) := by
  have hS : Γ.LinkClosed (Γ.Reaches v) := fun _ hl => reaches_link_iff v hl
  have hpos : 0 < (Γ.restrict (Γ.Reaches v)).instances.length := by
    rw [Interaction.restrict_length]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _)
      (rank_lt_length (S := Γ.Reaches v) hv (Interaction.Reaches.refl v))
  refine ⟨List.length_pos_iff.1 hpos, fun k hk => ?_⟩
  obtain ⟨n₀, -, h₀, hr₀⟩ := Interaction.exists_rank_eq_of_lt_restrict hpos
  obtain ⟨n, -, hn, rfl⟩ := Interaction.exists_rank_eq_of_lt_restrict hk
  have h := ((h₀.symm.trans hn).restrict hS h₀).2
  rwa [hr₀] at h

open Classical in
/-- **A matching is solvable exactly when its connected components are**, the restrictions to
the instances that each instance reaches. No hypothesis on the ends of the links is needed. -/
theorem solvable_iff_restrict_reaches :
    Γ.Solvable P ↔ ∀ n < Γ.instances.length, (Γ.restrict (Γ.Reaches n)).Solvable P :=
  ⟨fun h _ _ => Interaction.restrict_solvable h,
    fun h => solvable_of_components fun n hn =>
      (restrict_solvable_iff_solvesOn fun _ hl => (reaches_link_iff n hl).1).1 (h n hn)⟩

end Components

/-! ## The matching of a set of instances, numbered in the kept list -/

open Classical in
/-- The instances of `Γ` in `S`, in increasing order. -/
noncomputable def kept (Γ : TranscendentalSyntax.Interaction ι) (S : Nat → Prop) : List Nat :=
  (List.range Γ.instances.length).filter fun m => decide (S m)

theorem mem_kept {Γ : TranscendentalSyntax.Interaction ι} {S : Nat → Prop} {m : Nat} :
    m ∈ kept Γ S ↔ m < Γ.instances.length ∧ S m := by
  simp [kept]

theorem nodup_kept (Γ : TranscendentalSyntax.Interaction ι) (S : Nat → Prop) :
    (kept Γ S).Nodup :=
  List.nodup_range.filter _

/-- The new number of an instance of `S`: its place among the instances of `S`. -/
noncomputable def renumber (Γ : TranscendentalSyntax.Interaction ι) (S : Nat → Prop)
    (m : Nat) : Nat :=
  (kept Γ S).idxOf m

/-- The old number of an instance of the matching of `S`. -/
noncomputable def original (Γ : TranscendentalSyntax.Interaction ι) (S : Nat → Prop)
    (k : Nat) : Nat :=
  (kept Γ S).getD k 0

theorem original_renumber {Γ : TranscendentalSyntax.Interaction ι} {S : Nat → Prop} {m : Nat}
    (hm : m ∈ kept Γ S) : original Γ S (renumber Γ S m) = m := by
  unfold original renumber
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm),
    Option.getD_some, List.getElem_idxOf]

theorem renumber_injective {Γ : TranscendentalSyntax.Interaction ι} {S : Nat → Prop} {m m' : Nat}
    (hm : m ∈ kept Γ S) (hm' : m' ∈ kept Γ S) (h : renumber Γ S m = renumber Γ S m') : m = m' := by
  rw [← original_renumber hm, h, original_renumber hm']

theorem renumber_getElem {Γ : TranscendentalSyntax.Interaction ι} {S : Nat → Prop} {k : Nat}
    (hk : k < (kept Γ S).length) : renumber Γ S (kept Γ S)[k] = k :=
  (nodup_kept Γ S).idxOf_getElem k hk

open Classical in
/-- **The matching of the instances in `S`**: the instances of `Γ` in `S`, numbered in increasing
order, and the links of `Γ` whose first end is in `S`, renumbered. -/
noncomputable def restrict (Γ : TranscendentalSyntax.Interaction ι) (S : Nat → Prop) :
    TranscendentalSyntax.Interaction ι where
  instances := (kept Γ S).filterMap fun m => Γ.instances[m]?
  links := (Γ.links.filter fun l => decide (S l.1.inst)).map fun l =>
    (l.1.relabel (renumber Γ S), l.2.relabel (renumber Γ S))

theorem isSome_kept {Γ : TranscendentalSyntax.Interaction ι} {S : Nat → Prop} :
    ∀ m ∈ kept Γ S, (Γ.instances[m]?).isSome :=
  fun _ hm => by simpa using (mem_kept.mp hm).1

theorem length_restrict (Γ : TranscendentalSyntax.Interaction ι) (S : Nat → Prop) :
    (restrict Γ S).instances.length = (kept Γ S).length :=
  length_filterMap_of_isSome isSome_kept

theorem restrict_getElem? {Γ : TranscendentalSyntax.Interaction ι} {S : Nat → Prop} {k : Nat}
    (hk : k < (kept Γ S).length) :
    (restrict Γ S).instances[k]? = Γ.instances[(kept Γ S)[k]]? := by
  show ((kept Γ S).filterMap fun m => Γ.instances[m]?)[k]? = _
  rw [getElem?_filterMap_of_isSome isSome_kept k, List.getElem?_eq_getElem hk]
  rfl

theorem restrict_getElem?_renumber {Γ : TranscendentalSyntax.Interaction ι} {S : Nat → Prop}
    {m : Nat} (hm : m ∈ kept Γ S) :
    (restrict Γ S).instances[renumber Γ S m]? = Γ.instances[m]? := by
  unfold renumber
  rw [restrict_getElem? (List.idxOf_lt_length_of_mem hm), List.getElem_idxOf]

/-- The literal at a renumbered occurrence is the literal of `Γ`. -/
theorem literal_restrict {P : ι → Clause Symbol} {Γ : TranscendentalSyntax.Interaction ι}
    {S : Nat → Prop} {o : Occurrence} (ho : o.inst ∈ kept Γ S) :
    (restrict Γ S).literal P (o.relabel (renumber Γ S)) = Γ.literal P o := by
  simp only [Interaction.literal, Interaction.item, Occurrence.relabel_inst,
    Occurrence.relabel_pos, restrict_getElem?_renumber ho]

/-- The argument at a renumbered occurrence, with the variables of the new instance number. -/
theorem argument_restrict {P : ι → Clause Symbol} {Γ : TranscendentalSyntax.Interaction ι}
    {S : Nat → Prop} {o : Occurrence} (ho : o.inst ∈ kept Γ S) :
    (restrict Γ S).argument P (o.relabel (renumber Γ S)) =
      (Γ.literal P o).map fun a => a.arg.rename (slot (renumber Γ S o.inst)) := by
  simp only [Interaction.argument, literal_restrict ho, Occurrence.relabel_inst]

theorem mem_restrict_links {Γ : TranscendentalSyntax.Interaction ι} {S : Nat → Prop} {l' : Link} :
    l' ∈ (restrict Γ S).links ↔ ∃ l ∈ Γ.links, S l.1.inst ∧
      l' = (l.1.relabel (renumber Γ S), l.2.relabel (renumber Γ S)) := by
  simp only [restrict, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨l, ⟨hl, hS⟩, he⟩ => ⟨l, hl, hS, he.symm⟩,
    fun ⟨l, hl, hS, he⟩ => ⟨l, ⟨hl, hS⟩, he.symm⟩⟩

/-- The links of a matching join instances. -/
theorem IsMatching.inst_lt {P : ι → Clause Symbol} {R : Symbol → Prop}
    {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching P R Γ) {l : Link}
    (hl : l ∈ Γ.links) : l.1.inst < Γ.instances.length ∧ l.2.inst < Γ.instances.length := by
  obtain ⟨a, b, ha, hb, -⟩ := hΓ.partners l hl
  exact ⟨Interaction.inst_lt_of_literal_eq_some ha, Interaction.inst_lt_of_literal_eq_some hb⟩

/-! ## Agreement with the core's restriction -/

/-- The kept instances are the core's positions of `S`. -/
theorem kept_eq_positions (Γ : TranscendentalSyntax.Interaction ι) (S : Nat → Prop)
    [DecidablePred S] : kept Γ S = positions S Γ.instances.length := by
  unfold kept positions
  congr 1
  funext m
  congr

/-- The new number of a kept instance is its rank. -/
theorem renumber_eq_rank {Γ : TranscendentalSyntax.Interaction ι} {S : Nat → Prop}
    [DecidablePred S] {m : Nat} (hm : m ∈ kept Γ S) : renumber Γ S m = rank S m := by
  obtain ⟨hlt, hSm⟩ := mem_kept.mp hm
  have hr : rank S m < (kept Γ S).length := by
    rw [kept_eq_positions]
    exact rank_lt_length hlt hSm
  have hget : (kept Γ S)[rank S m] = m := by
    have h := getElem?_positions_rank (S := S) hlt hSm
    rw [← kept_eq_positions, List.getElem?_eq_getElem hr] at h
    exact Option.some.inj h
  have h := renumber_getElem hr
  rwa [hget] at h

/-- **The matching of a set of instances is the core's restriction to it**, when the ends of the
links are instances and every link that leaves `S` ends in `S`. Both keep the instances in `S`, in
their order; the links whose first end is in `S` are then those with both ends in `S`; and the
place of a kept instance in the kept list is its rank. Without the two hypotheses the operations
differ: a link from instance `0` to instance `1`, with only `0` in `S`, is kept here with an end
at no instance and dropped by the core's restriction. -/
theorem restrict_eq_restrict {Γ : TranscendentalSyntax.Interaction ι} {S : Nat → Prop}
    [DecidablePred S]
    (hΓ : ∀ l ∈ Γ.links, l.1.inst < Γ.instances.length ∧ l.2.inst < Γ.instances.length)
    (hS : ∀ l ∈ Γ.links, S l.1.inst → S l.2.inst) :
    restrict Γ S = Γ.restrict S := by
  have hrel : ∀ o : Occurrence, o.inst < Γ.instances.length → S o.inst →
      o.relabel (renumber Γ S) = o.relabel (rank S) := fun o hlt hSo => by
    simp only [Occurrence.relabel, renumber_eq_rank (mem_kept.mpr ⟨hlt, hSo⟩)]
  unfold restrict Interaction.restrict
  rw [kept_eq_positions Γ S]
  congr 1
  refine (List.map_congr_left fun l hl => ?_).trans
    (congrArg (List.map _) (List.filter_congr fun l hl => ?_))
  · obtain ⟨hl, h⟩ := List.mem_filter.1 hl
    have h₁ : S l.1.inst := by simpa using h
    rw [hrel l.1 (hΓ l hl).1 h₁, hrel l.2 (hΓ l hl).2 (hS l hl h₁)]
  · simp only [decide_eq_decide]
    exact ⟨fun h => ⟨h, hS l hl h⟩, And.left⟩

section Restrict

variable {P : ι → Clause Symbol} {Γ : TranscendentalSyntax.Interaction ι} {S : Nat → Prop}
  (hΓ : ∀ l ∈ Γ.links, l.1.inst < Γ.instances.length ∧ l.2.inst < Γ.instances.length)
  (hS : ∀ l ∈ Γ.links, S l.1.inst → S l.2.inst)
include hΓ hS

theorem kept_of_link {l : Link} (hl : l ∈ Γ.links) (h : S l.1.inst) :
    l.1.inst ∈ kept Γ S ∧ l.2.inst ∈ kept Γ S :=
  ⟨mem_kept.mpr ⟨(hΓ l hl).1, h⟩, mem_kept.mpr ⟨(hΓ l hl).2, hS l hl h⟩⟩

/-- A solution of the matching of `S` gives one of the links of `S`. -/
theorem solvesOn_of_restrict {σ : Nat → Term Symbol}
    (h : Solves ((restrict Γ S).equations P) σ) :
    SolvesOn P Γ S fun z => σ (renameSlots (renumber Γ S) z) := by
  intro l hl hSl s t hs ht
  obtain ⟨h₁, h₂⟩ := kept_of_link hΓ hS hl hSl
  obtain ⟨a, ha, rfl⟩ := Interaction.argument_eq_some.mp hs
  obtain ⟨b, hb, rfl⟩ := Interaction.argument_eq_some.mp ht
  have hl' : (l.1.relabel (renumber Γ S), l.2.relabel (renumber Γ S)) ∈ (restrict Γ S).links :=
    mem_restrict_links.mpr ⟨l, hl, hSl, rfl⟩
  have he := Interaction.solves_equations_iff.1 h _ hl' _ _
    (by rw [argument_restrict h₁, ha]; rfl) (by rw [argument_restrict h₂, hb]; rfl)
  simp only [Term.subst_rename, renameSlots_slot] at he ⊢
  exact he

/-- A solution of the links of `S` gives one of the matching of `S`. -/
theorem restrict_solves_of_solvesOn {σ : Nat → Term Symbol} (h : SolvesOn P Γ S σ) :
    Solves ((restrict Γ S).equations P) fun z => σ (renameSlots (original Γ S) z) := by
  refine Interaction.solves_equations_iff.2 fun l' hl' s t hs ht => ?_
  obtain ⟨l, hl, hSl, rfl⟩ := mem_restrict_links.mp hl'
  obtain ⟨h₁, h₂⟩ := kept_of_link hΓ hS hl hSl
  rw [argument_restrict h₁] at hs
  rw [argument_restrict h₂] at ht
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ht
  have he := h l hl hSl _ _ (by rw [Interaction.argument, ha]; rfl)
    (by rw [Interaction.argument, hb]; rfl)
  simp only [Term.subst_rename, renameSlots_slot, original_renumber h₁,
    original_renumber h₂] at he ⊢
  exact he

/-- **The matching of `S` is solvable exactly when the links of `S` are**: it is the core's
restriction to `S` (`restrict_eq_restrict`, `restrict_solvable_iff_solvesOn`). -/
theorem restrict_solvable_iff : (restrict Γ S).Solvable P ↔ ∃ σ, SolvesOn P Γ S σ := by
  classical
  rw [restrict_eq_restrict hΓ hS]
  exact restrict_solvable_iff_solvesOn hS

end Restrict

open Classical in
/-- **The matching of a set of instances closed under links is a matching**: it is the core's
restriction to the set (`restrict_eq_restrict`, `IsMatching.restrict`). -/
theorem isMatching_restrict {P : ι → Clause Symbol} {R : Symbol → Prop}
    {Γ : TranscendentalSyntax.Interaction ι} {S : Nat → Prop} (hΓ : IsMatching P R Γ)
    (hS : ∀ l ∈ Γ.links, S l.1.inst → S l.2.inst) : IsMatching P R (restrict Γ S) := by
  rw [restrict_eq_restrict (fun l hl => hΓ.inst_lt hl) hS]
  exact hΓ.restrict S

/-- Reaching within a set of instances closed under links, renumbered. -/
theorem reaches_restrict {Γ : TranscendentalSyntax.Interaction ι} {S : Nat → Prop}
    (hS : ∀ l ∈ Γ.links, S l.1.inst ↔ S l.2.inst) {a b : Nat} (h : Γ.Reaches a b)
    (hSa : S a) : (restrict Γ S).Reaches (renumber Γ S a) (renumber Γ S b) := by
  induction h with
  | refl => exact .refl _
  | @tail m c hm hadj ih =>
    have hSm : S m := Interaction.Reaches.closed hS hm hSa
    obtain ⟨l, hl, hj⟩ := hadj
    have hS₁ : S l.1.inst := by
      rcases hj with ⟨h₁, -⟩ | ⟨-, h₂⟩
      · rwa [h₁]
      · exact (hS l hl).2 (h₂ ▸ hSm)
    refine .tail ih ⟨_, mem_restrict_links.mpr ⟨l, hl, hS₁, rfl⟩, ?_⟩
    rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨by simp [h₁], by simp [h₂]⟩
    · exact Or.inr ⟨by simp [h₁], by simp [h₂]⟩

/-- **The matching of the instances that `v` reaches is connected**: the connected component of
`v`. -/
theorem connected_restrict {Γ : TranscendentalSyntax.Interaction ι} {v : Nat}
    (hv : v < Γ.instances.length) : Connected (restrict Γ (Γ.Reaches v)) := by
  have hvk : v ∈ kept Γ (Γ.Reaches v) := mem_kept.mpr ⟨hv, .refl _⟩
  have hpos : 0 < (kept Γ (Γ.Reaches v)).length := List.length_pos_of_mem hvk
  refine ⟨?_, fun k hk => ?_⟩
  · rw [← List.length_pos_iff, length_restrict]
    exact hpos
  · rw [length_restrict] at hk
    have h₀ := (mem_kept.mp (List.getElem_mem hpos)).2
    have hk' := (mem_kept.mp (List.getElem_mem hk)).2
    have hr := reaches_restrict (fun l hl => reaches_link_iff v hl) (h₀.symm.trans hk') h₀
    rwa [renumber_getElem hpos, renumber_getElem hk] at hr

/-- **A matching is solvable exactly when its connected components are**, as matchings of sets of
instances: they are the core's restrictions (`restrict_eq_restrict`,
`solvable_iff_restrict_reaches`). -/
theorem solvable_iff_components {P : ι → Clause Symbol} {Γ : TranscendentalSyntax.Interaction ι}
    (hΓ : ∀ l ∈ Γ.links, l.1.inst < Γ.instances.length ∧ l.2.inst < Γ.instances.length) :
    Γ.Solvable P ↔ ∀ n < Γ.instances.length, (restrict Γ (Γ.Reaches n)).Solvable P := by
  classical
  refine solvable_iff_restrict_reaches.trans (forall₂_congr fun n _ => ?_)
  rw [restrict_eq_restrict hΓ fun _ hl => (reaches_link_iff n hl).1]

/-- **(H) needs only the connected matchings** (hypothesis (H) of Paper IV (Resources) at main
1bc4e5e9, Section 7, opening; the first step of Proposition 7.4 "Low cycle rank", RES-074): every
matching is solvable exactly when every connected matching is, as a matching is solvable exactly
when its connected components, the core's restrictions to the instances that each instance
reaches, are. -/
theorem satisfiesH_iff_connected {P : ι → Clause Symbol} {R : Symbol → Prop} :
    SatisfiesH P R ↔
      ∀ Γ : TranscendentalSyntax.Interaction ι, IsMatching P R Γ → Connected Γ → Γ.Solvable P := by
  classical
  constructor
  · intro h Γ hΓ _
    exact h Γ hΓ
  · intro h Γ hΓ
    exact solvable_iff_restrict_reaches.2 fun n hn =>
      h _ (hΓ.restrict _) (connected_restrict_reaches hn)

end Matchings
end Contraction
