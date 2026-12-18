import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Nodup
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
* **The matching of a set of instances** (`restrict`): the instances in `S`, numbered in
  increasing order (`kept`), and the links whose first end is in `S`, renumbered. Its literals
  are those of `Γ` (`literal_restrict`), it is a matching when `Γ` is and `S` is closed under links
  (`isMatching_restrict`), and its equations are solvable exactly when the links of `S` are
  (`restrict_solvable_iff`). The matching of the instances that `v` reaches is connected
  (`connected_restrict`): it is the connected component of `v`.
* **A matching is solvable exactly when its connected components are**
  (`solvable_iff_components`), and so **(H) holds exactly when every connected matching is
  solvable** (`satisfiesH_iff_connected`).

Uses, from the core: `Interaction` with `instances`, `links`, `endpoints`, `item`, `literal`,
`argument`, `equations`, `Solvable`, `Adjacent`, `Reaches`, `Reaches.single`, `Reaches.trans`,
`Reaches.symm`, `Reaches.closed`, `argument_eq_some`, `inst_lt_of_argument_eq_some`,
`inst_lt_of_literal_eq_some`, `solves_equations_iff`; `Occurrence.relabel`; `slot`, `unslot`,
`unslot_slot`, `renameSlots`, `renameSlots_slot`; `Term.subst_rename`. From Lean's library and
Mathlib: `List.idxOf`, `List.getElem_idxOf`, `List.idxOf_lt_length_of_mem`,
`List.Nodup.idxOf_getElem`, `List.Nodup.map_on`, `List.Sublist.flatMap`. From this package:
`Width/Matchings.lean` (`IsMatching`, `Connected`, `SatisfiesH`, `IsMatching.partners`,
`IsMatching.disjoint`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax FiniteUnification

universe u v w
variable {ι : Type u} {Symbol : Type v}

/-! ## Lists whose members all map to a value -/

theorem getElem?_filterMap_of_isSome {α : Type v} {β : Type w} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → ∀ k : Nat, (l.filterMap f)[k]? = l[k]?.bind f
  | [], _, k => by simp
  | a :: l, h, k => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    rw [List.filterMap_cons, hb]
    cases k with
    | zero => simp [hb]
    | succ k =>
      simpa using getElem?_filterMap_of_isSome (fun a' ha' => h a' (List.mem_cons_of_mem a ha')) k

theorem length_filterMap_of_isSome {α : Type v} {β : Type w} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    rw [List.filterMap_cons, hb, List.length_cons, List.length_cons,
      length_filterMap_of_isSome (fun a' ha' => h a' (List.mem_cons_of_mem a ha'))]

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

/-! ## The matching of a set of instances -/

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

/-- **The matching of `S` is solvable exactly when the links of `S` are.** -/
theorem restrict_solvable_iff : (restrict Γ S).Solvable P ↔ ∃ σ, SolvesOn P Γ S σ :=
  ⟨fun ⟨_, h⟩ => ⟨_, solvesOn_of_restrict hΓ hS h⟩,
    fun ⟨_, h⟩ => ⟨_, restrict_solves_of_solvesOn hΓ hS h⟩⟩

end Restrict

open Classical in
/-- **The matching of a set of instances closed under links is a matching.** -/
theorem isMatching_restrict {P : ι → Clause Symbol} {R : Symbol → Prop}
    {Γ : TranscendentalSyntax.Interaction ι} {S : Nat → Prop} (hΓ : IsMatching P R Γ)
    (hS : ∀ l ∈ Γ.links, S l.1.inst → S l.2.inst) : IsMatching P R (restrict Γ S) := by
  have hb := fun l (hl : l ∈ Γ.links) => hΓ.inst_lt hl
  constructor
  · intro l' hl'
    obtain ⟨l, hl, hSl, rfl⟩ := mem_restrict_links.mp hl'
    obtain ⟨h₁, h₂⟩ := kept_of_link hb hS hl hSl
    obtain ⟨a, b, ha, hb', hR, hc⟩ := hΓ.partners l hl
    exact ⟨a, b, by rw [literal_restrict h₁, ha], by rw [literal_restrict h₂, hb'], hR, hc⟩
  · have hends : (restrict Γ S).endpoints =
        ((Γ.links.filter fun l => decide (S l.1.inst)).flatMap fun l => [l.1, l.2]).map
          (Occurrence.relabel (renumber Γ S)) := by
      simp [Interaction.endpoints, restrict, List.flatMap_map, List.map_flatMap]
    rw [hends]
    have hsub : ((Γ.links.filter fun l => decide (S l.1.inst)).flatMap fun l => [l.1, l.2]).Sublist
        Γ.endpoints := (List.filter_sublist).flatMap _
    refine List.Nodup.map_on ?_ (hΓ.disjoint.sublist hsub)
    have hmem : ∀ o ∈ (Γ.links.filter fun l => decide (S l.1.inst)).flatMap (fun l => [l.1, l.2]),
        o.inst ∈ kept Γ S := by
      intro o ho
      simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_cons,
        List.not_mem_nil, or_false] at ho
      obtain ⟨l, ⟨hl, hSl⟩, rfl | rfl⟩ := ho
      · exact (kept_of_link hb hS hl hSl).1
      · exact (kept_of_link hb hS hl hSl).2
    intro o ho o' ho' he
    have hi := renumber_injective (hmem o ho) (hmem o' ho')
      (congrArg Occurrence.inst he)
    have hp := congrArg Occurrence.pos he
    simp only [Occurrence.relabel_pos] at hp
    cases o
    cases o'
    simp_all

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

/-- **A matching is solvable exactly when its connected components are.** -/
theorem solvable_iff_components {P : ι → Clause Symbol} {Γ : TranscendentalSyntax.Interaction ι}
    (hΓ : ∀ l ∈ Γ.links, l.1.inst < Γ.instances.length ∧ l.2.inst < Γ.instances.length) :
    Γ.Solvable P ↔ ∀ n < Γ.instances.length, (restrict Γ (Γ.Reaches n)).Solvable P := by
  constructor
  · rintro ⟨σ, hσ⟩ n _
    refine (restrict_solvable_iff hΓ (fun l hl => (reaches_link_iff n hl).1)).2
      ⟨σ, fun l hl _ s t hs ht => ?_⟩
    exact Interaction.solves_equations_iff.1 hσ l hl s t hs ht
  · intro h
    exact solvable_of_components fun n hn =>
      (restrict_solvable_iff hΓ (fun l hl => (reaches_link_iff n hl).1)).1 (h n hn)

/-- **(H) needs only the connected matchings** (hypothesis (H) of Paper IV (Resources) at main
1bc4e5e9, Section 7, opening; the first step of Proposition 7.4 "Low cycle rank", RES-074): every
matching is solvable exactly when every connected matching is, as a matching is solvable exactly
when its connected components are. -/
theorem satisfiesH_iff_connected {P : ι → Clause Symbol} {R : Symbol → Prop} :
    SatisfiesH P R ↔
      ∀ Γ : TranscendentalSyntax.Interaction ι, IsMatching P R Γ → Connected Γ → Γ.Solvable P := by
  constructor
  · intro h Γ hΓ _
    exact h Γ hΓ
  · intro h Γ hΓ
    have hb := fun l (hl : l ∈ Γ.links) => hΓ.inst_lt hl
    exact (solvable_iff_components hb).2 fun n hn =>
      h _ (isMatching_restrict hΓ fun l hl => (reaches_link_iff n hl).1) (connected_restrict hn)

end Matchings
end Contraction
