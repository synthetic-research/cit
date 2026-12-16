import TranscendentalSyntax.Execution.Execution
import TranscendentalSyntax.Execution.Trees
import TranscendentalSyntax.Interactions.Invariance
import TranscendentalSyntax.Interactions.Slots

/-!
# Cyclic covers

An accepted interaction with a link that is not a bridge has accepted covers of every degree,
pairwise not isomorphic, so its programme has infinitely many classes. Hence, when a programme
has finitely many classes, every accepted interaction is a tree.

* **The cover** (`Interaction.cover δ l₀ n`) of degree `n` of an interaction `δ` along its link
  `l₀`: `n` copies of the instances of `δ`, instance `m` of copy `c` being instance `N * c + m`,
  where `N` is the number of instances of `δ`. Each link other than `l₀` is copied inside each
  copy, and copy `c` of `l₀` goes from copy `c` to copy `(c + 1) % n`
  (`Interaction.coverLink`, `Interaction.arrival`).
* **Covers are accepted** (`Interaction.Accepted.cover`), for every completion, when `l₀` is not
  a bridge and `n ≥ 1`:
  - each link of the cover joins the literals that its original joins, and the copies of
    disjoint links are disjoint;
  - the cover is connected, because without `l₀` each copy is connected and the copies of `l₀`
    join copy `c` to copy `c + 1`;
  - the variable `x` of instance `q` of the cover takes the value that a solution of `δ` gives
    the variable `x` of instance `q % N` (`Interaction.coverSubst`); this reads the slot numbers
    back with `renameSlots` (`Interactions/Slots.lean`);
  - every literal at an occurrence of the cover is the literal at the corresponding occurrence of
    `δ`, which the completion requires exactly when it requires the original; and each end of a
    link of `δ` is an end of some copy of that link.
* **Covers of different degrees are not isomorphic** (`Interaction.cover_not_isomorphic`), since
  an isomorphism keeps the number of instances (`Interaction.Iso.instances_length_eq`).
* **Infinitely many classes** (`Execution.not_finiteClasses_of_not_isBridge`): if an accepted
  interaction has a link that is not a bridge, no list of interactions represents every class.
  Hence **finitely many classes make every accepted interaction a tree**
  (`Execution.isTree_of_finiteClasses`, `Execution.isTree_rep_of_finiteClasses`).

Sources. This is the paper's Fact 2.17 (`fact:F3`, item F34): "If a correct saturated
ray-injective diagram over Φ has an edge on a cycle, then Ex(Φ) has infinitely many classes.
Hence, when Ex(Φ) is finite, every class of Φ is a tree: its multigraph has no cycle, no loop
and no parallel edges." Here it holds for every completion, not only for structural
maximality (ES2022's saturation): a correct diagram is a solvable interaction, an edge on a cycle
a link that is not a bridge (`Interaction.not_isBridge_iff`), and a tree an interaction whose
links are all bridges, which in a connected interaction excludes loops and parallel links
(`Interaction.IsTree.not_loop`, `Interaction.IsTree.not_parallel`). ES2022 states the step in
the proofs of its Theorem 4.31 and Corollary 4.32: "the presence of cycles in correctness
hypergraphs is linked to the generation of infinitely many correct saturated diagrams"; its
Example 4.21 unfolds cycles into "infinitely many saturated correct diagrams". The old library
proves the fact as `RawConstellation.not_finiteClasses_of_onCycle`.
-/

namespace TranscendentalSyntax

universe u v

namespace Interaction

variable {ι : Type u} {Symbol : Type v}

/-- The substitution of a cover: the variable `x` of instance `q` takes the value that `ρ` gives
the variable `x` of instance `q % N`. -/
def coverSubst (N : Nat) (ρ : Nat → Term Symbol) (y : Nat) : Term Symbol :=
  ρ (renameSlots (· % N) y)

theorem coverSubst_slot (N : Nat) (ρ : Nat → Term Symbol) (q x : Nat) :
    coverSubst N ρ (slot q x) = ρ (slot (q % N) x) := by
  simp only [coverSubst, renameSlots_slot]

/-! ## Copies -/

/-- The copy at which copy `c` of the link `l` arrives, in the cover of degree `n` along `l₀`:
the next copy, cyclically, for `l₀`, and copy `c` itself for every other link. -/
def arrival (n : Nat) (l₀ l : Link) (c : Nat) : Nat :=
  if l = l₀ then (c + 1) % n else c

theorem arrival_of_ne {n : Nat} {l₀ l : Link} (h : l ≠ l₀) (c : Nat) : arrival n l₀ l c = c :=
  ite_eq_right h

theorem arrival_self (n : Nat) (l₀ : Link) (c : Nat) : arrival n l₀ l₀ c = (c + 1) % n :=
  ite_eq_left rfl

private theorem succ_mod_eq {c n : Nat} (hc : c < n) :
    (c + 1) % n = if c + 1 < n then c + 1 else 0 := by
  by_cases h : c + 1 < n
  · rw [ite_eq_left h]
    exact Nat.mod_eq_of_lt h
  · rw [ite_eq_right h, show c + 1 = n by omega, Nat.mod_self]

theorem arrival_lt {n : Nat} {l₀ l : Link} {c : Nat} (hc : c < n) : arrival n l₀ l c < n := by
  unfold arrival
  split
  · exact Nat.mod_lt _ (by omega)
  · exact hc

theorem arrival_injective {n : Nat} {l₀ l : Link} {c c' : Nat} (hc : c < n) (hc' : c' < n)
    (h : arrival n l₀ l c = arrival n l₀ l c') : c = c' := by
  unfold arrival at h
  split at h
  · rw [succ_mod_eq hc, succ_mod_eq hc'] at h
    split at h <;> split at h <;> omega
  · exact h

/-- Every copy is the arrival of some copy of each link. -/
theorem exists_arrival {n : Nat} (l₀ l : Link) {c : Nat} (hc : c < n) :
    ∃ c' < n, arrival n l₀ l c' = c := by
  by_cases h : l = l₀
  · subst h
    refine ⟨if c = 0 then n - 1 else c - 1, by split <;> omega, ?_⟩
    rw [arrival_self]
    by_cases hc0 : c = 0
    · rw [ite_eq_left hc0, show n - 1 + 1 = n by omega, Nat.mod_self, hc0]
    · rw [ite_eq_right hc0, show c - 1 + 1 = c by omega]
      exact Nat.mod_eq_of_lt hc
  · exact ⟨c, hc, arrival_of_ne h c⟩

private theorem copy_div {N c m : Nat} (hm : m < N) : (N * c + m) / N = c := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm, Nat.add_zero]

private theorem copy_mod {N c m : Nat} (hm : m < N) : (N * c + m) % N = m := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

/-- **Copies of occurrences are different**, unless they are copies of one occurrence in one
copy. -/
theorem relabel_copy_inj {N c c' : Nat} {o o' : Occurrence} (ho : o.inst < N) (ho' : o'.inst < N)
    (h : o.relabel (N * c + ·) = o'.relabel (N * c' + ·)) : c = c' ∧ o = o' := by
  have hi : N * c + o.inst = N * c' + o'.inst := congrArg Occurrence.inst h
  have hp : o.pos = o'.pos := by
    have := congrArg Occurrence.pos h
    exact this
  have hc : c = c' := by rw [← copy_div (c := c) ho, ← copy_div (c := c') ho', hi]
  subst hc
  refine ⟨rfl, ?_⟩
  have hinst : o.inst = o'.inst := by omega
  cases o
  cases o'
  simp only [Occurrence.mk.injEq] at hinst hp ⊢
  exact ⟨hinst, hp⟩

/-! ## The cover -/

/-- Copy `c` of the link `l`, in the cover of degree `n` along `l₀` of an interaction with `N`
instances: instance `m` of copy `c` is instance `N * c + m`, and the copy of `l` leaves copy `c`
and arrives in copy `arrival n l₀ l c`. -/
def coverLink (N n : Nat) (l₀ : Link) (c : Nat) (l : Link) : Link :=
  (l.1.relabel (N * c + ·), l.2.relabel (N * arrival n l₀ l c + ·))

/-- **The cyclic cover** of degree `n` of `δ` along its link `l₀`: `n` copies of the instances of
`δ`, instance `m` of copy `c` being instance `N * c + m`, where `N` is the number of instances of
`δ`. Each link other than `l₀` is copied inside each copy, and copy `c` of `l₀` goes from copy
`c` to copy `(c + 1) % n`. -/
def cover (δ : Interaction ι) (l₀ : Link) (n : Nat) : Interaction ι where
  instances := (List.range n).flatMap fun _ => δ.instances
  links := (List.range n).flatMap fun c => δ.links.map (coverLink δ.instances.length n l₀ c)

private theorem length_flatMap_range_const {α : Type u} (L : List α) (n : Nat) :
    ((List.range n).flatMap fun _ => L).length = L.length * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
      Nat.mul_succ]

private theorem getElem?_flatMap_range_const {α : Type u} (L : List α) {n c m : Nat}
    (hc : c < n) (hm : m < L.length) :
    ((List.range n).flatMap fun _ => L)[L.length * c + m]? = L[m]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases h : c < n
    · have hle : L.length * (c + 1) ≤ L.length * n := Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at hle
      rw [List.getElem?_append_left (by rw [length_flatMap_range_const]; omega), ih h]
    · have hcn : c = n := by omega
      subst hcn
      rw [List.getElem?_append_right (by rw [length_flatMap_range_const]; omega),
        length_flatMap_range_const, show L.length * c + m - L.length * c = m by omega]

/-- The cover of degree `n` has `n` copies of each instance. -/
@[simp] theorem cover_length (δ : Interaction ι) (l₀ : Link) (n : Nat) :
    (δ.cover l₀ n).instances.length = δ.instances.length * n :=
  length_flatMap_range_const _ _

theorem cover_getElem? (δ : Interaction ι) (l₀ : Link) {n c m : Nat} (hc : c < n)
    (hm : m < δ.instances.length) :
    (δ.cover l₀ n).instances[δ.instances.length * c + m]? = δ.instances[m]? :=
  getElem?_flatMap_range_const _ hc hm

theorem item_cover (P : ι → Clause Symbol) (δ : Interaction ι) (l₀ : Link) {n c : Nat}
    (hc : c < n) {o : Occurrence} (ho : o.inst < δ.instances.length) :
    (δ.cover l₀ n).item P (o.relabel (δ.instances.length * c + ·)) = δ.item P o := by
  simp only [item, Occurrence.relabel_inst, Occurrence.relabel_pos, cover_getElem? δ l₀ hc ho]

/-- **The literal at a copy of an occurrence is the literal at the occurrence.** -/
theorem literal_cover (P : ι → Clause Symbol) (δ : Interaction ι) (l₀ : Link) {n c : Nat}
    (hc : c < n) {o : Occurrence} (ho : o.inst < δ.instances.length) :
    (δ.cover l₀ n).literal P (o.relabel (δ.instances.length * c + ·)) = δ.literal P o := by
  simp only [literal, item_cover P δ l₀ hc ho]

theorem argument_cover (P : ι → Clause Symbol) (δ : Interaction ι) (l₀ : Link) {n c : Nat}
    (hc : c < n) {o : Occurrence} (ho : o.inst < δ.instances.length) :
    (δ.cover l₀ n).argument P (o.relabel (δ.instances.length * c + ·)) =
      (δ.literal P o).map fun a => a.arg.rename (slot (δ.instances.length * c + o.inst)) := by
  simp only [argument, literal_cover P δ l₀ hc ho, Occurrence.relabel_inst]

theorem mem_cover_links {δ : Interaction ι} {l₀ L : Link} {n : Nat} :
    L ∈ (δ.cover l₀ n).links ↔
      ∃ c < n, ∃ l ∈ δ.links, coverLink δ.instances.length n l₀ c l = L := by
  simp only [cover, List.mem_flatMap, List.mem_range, List.mem_map]

/-! ## Covers are accepted -/

variable {P : ι → Clause Symbol} {A : Symbol → Prop} {δ : Interaction ι} {l₀ : Link} {n : Nat}

theorem cover_nonempty (hδ : δ.Admissible P A) (hn : 0 < n) : (δ.cover l₀ n).instances ≠ [] := by
  rw [← List.length_pos_iff, cover_length]
  exact Nat.mul_pos hδ.length_pos hn

theorem cover_complementary (hδ : δ.Admissible P A) :
    ∀ L ∈ (δ.cover l₀ n).links, ∃ a b, (δ.cover l₀ n).literal P L.1 = some a ∧
      (δ.cover l₀ n).literal P L.2 = some b ∧ A a.symbol ∧ a.Complementary b := by
  intro L hL
  obtain ⟨c, hc, l, hl, rfl⟩ := mem_cover_links.1 hL
  obtain ⟨a, b, ha, hb, hA, hab⟩ := hδ.complementary l hl
  have hlt := hδ.inst_lt_of_mem_links hl
  refine ⟨a, b, ?_, ?_, hA, hab⟩
  · rw [← ha]
    exact literal_cover P δ l₀ hc hlt.1
  · rw [← hb]
    exact literal_cover P δ l₀ (arrival_lt hc) hlt.2

/-- **The copies of disjoint links are disjoint.** -/
theorem cover_disjoint (hδ : δ.Admissible P A) : (δ.cover l₀ n).endpoints.Nodup := by
  have hd := hδ.disjoint
  have hpw := (endpoints_nodup_iff.1 hd).2
  rw [endpoints_nodup_iff]
  refine ⟨?_, ?_⟩
  · intro L hL he
    obtain ⟨c, _, l, hl, rfl⟩ := mem_cover_links.1 hL
    have hlt := hδ.inst_lt_of_mem_links hl
    exact fst_ne_snd hd hl hl (relabel_copy_inj hlt.1 hlt.2 he).2
  · show List.Pairwise _
      ((List.range n).flatMap fun c => δ.links.map (coverLink δ.instances.length n l₀ c))
    rw [List.pairwise_flatMap]
    refine ⟨fun c _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ hpw
      intro l l' hl hl' h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hlt := hδ.inst_lt_of_mem_links hl
      have hlt' := hδ.inst_lt_of_mem_links hl'
      exact ⟨fun e => h1 (relabel_copy_inj hlt.1 hlt'.1 e).2,
        fun e => h2 (relabel_copy_inj hlt.1 hlt'.2 e).2,
        fun e => h3 (relabel_copy_inj hlt.2 hlt'.1 e).2,
        fun e => h4 (relabel_copy_inj hlt.2 hlt'.2 e).2⟩
    · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro c c' hc hc' hlt L hL L' hL'
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hL
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hL'
      have hb := hδ.inst_lt_of_mem_links hl
      have hb' := hδ.inst_lt_of_mem_links hl'
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
      · have := (relabel_copy_inj hb.1 hb'.1 e).1
        omega
      · exact fst_ne_snd hd hl hl' (relabel_copy_inj hb.1 hb'.2 e).2
      · exact fst_ne_snd hd hl' hl (relabel_copy_inj hb.2 hb'.1 e).2.symm
      · obtain ⟨hcc, he⟩ := relabel_copy_inj hb.2 hb'.2 e
        have hll : l = l' := link_eq_of_mem hd hl hl' (Or.inr rfl) (Or.inr he)
        subst hll
        have := arrival_injective (List.mem_range.1 hc) (List.mem_range.1 hc') hcc
        omega

/-- Inside one copy, the cover reaches what `δ` reaches without `l₀`. -/
theorem cover_reaches_copy {c : Nat} (hc : c < n) {a b : Nat}
    (h : (δ.removeLink l₀).Reaches a b) :
    (δ.cover l₀ n).Reaches (δ.instances.length * c + a) (δ.instances.length * c + b) := by
  refine Reaches.map (δ.instances.length * c + ·) (fun hadj => ?_) h
  obtain ⟨l, hl, hne, hj⟩ := adjacent_removeLink.1 hadj
  refine ⟨coverLink δ.instances.length n l₀ c l, mem_cover_links.2 ⟨c, hc, l, hl, rfl⟩, ?_⟩
  simp only [coverLink, Occurrence.relabel_inst, arrival_of_ne hne]
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
  · exact Or.inr ⟨by rw [h1], by rw [h2]⟩

/-- **The cover along a link that is not a bridge is connected**: without `l₀` each copy is
connected, and copy `c` of `l₀` joins copy `c` to copy `c + 1`. -/
theorem cover_connected (hδ : δ.Admissible P A) (hl₀ : l₀ ∈ δ.links) (hb : ¬ δ.IsBridge l₀) :
    ∀ q < (δ.cover l₀ n).instances.length, (δ.cover l₀ n).Reaches 0 q := by
  have hr := reaches_removeLink_of_not_isBridge hl₀ hb
  have hN := hδ.length_pos
  have hends := hδ.inst_lt_of_mem_links hl₀
  have copies : ∀ c < n, (δ.cover l₀ n).Reaches 0 (δ.instances.length * c) := by
    intro c
    induction c with
    | zero =>
      intro _
      rw [Nat.mul_zero]
      exact .refl 0
    | succ c ih =>
      intro hc
      have h1 : (δ.cover l₀ n).Reaches 0 (δ.instances.length * c + l₀.1.inst) :=
        (ih (by omega)).trans (cover_reaches_copy (by omega) (hr _ hends.1))
      have h2 : (δ.cover l₀ n).Adjacent (δ.instances.length * c + l₀.1.inst)
          (δ.instances.length * (c + 1) + l₀.2.inst) := by
        refine ⟨coverLink δ.instances.length n l₀ c l₀,
          mem_cover_links.2 ⟨c, by omega, l₀, hl₀, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
        simp only [coverLink, Occurrence.relabel_inst, arrival_self, Nat.mod_eq_of_lt hc]
      have h3 : (δ.cover l₀ n).Reaches (δ.instances.length * (c + 1) + l₀.2.inst)
          (δ.instances.length * (c + 1)) :=
        (cover_reaches_copy hc (hr _ hends.2)).symm
      exact (h1.tail h2).trans h3
  intro q hq
  rw [cover_length] at hq
  have hqc : q / δ.instances.length < n :=
    (Nat.div_lt_iff_lt_mul hN).2 (by rw [Nat.mul_comm]; exact hq)
  have := (copies _ hqc).trans (cover_reaches_copy hqc (hr _ (Nat.mod_lt q hN)))
  rwa [Nat.div_add_mod] at this

/-- **The cover of a solvable interaction is solvable**: the variable `x` of instance `q` of the
cover takes the value that a solution gives the variable `x` of instance `q % N`. -/
theorem cover_solvable (hδ : δ.Admissible P A) (hs : δ.Solvable P) :
    (δ.cover l₀ n).Solvable P := by
  obtain ⟨ρ, hρ⟩ := hs
  refine ⟨coverSubst δ.instances.length ρ, ?_⟩
  have key : ∀ (t : Term Symbol) (c m : Nat), m < δ.instances.length →
      (t.rename (slot (δ.instances.length * c + m))).subst (coverSubst δ.instances.length ρ) =
        (t.rename (slot m)).subst ρ := by
    intro t c m hm
    rw [Term.subst_rename, Term.subst_rename]
    simp only [coverSubst_slot, copy_mod hm]
  rintro ⟨s, t⟩ he
  obtain ⟨L, hL, h1, h2⟩ := mem_equations.1 he
  obtain ⟨c, hc, l, hl, rfl⟩ := mem_cover_links.1 hL
  have hlt := hδ.inst_lt_of_mem_links hl
  obtain ⟨a, b, ha, hb, -, -⟩ := hδ.complementary l hl
  have h1' : (δ.cover l₀ n).argument P (l.1.relabel (δ.instances.length * c + ·)) = some s := h1
  have h2' : (δ.cover l₀ n).argument P
      (l.2.relabel (δ.instances.length * arrival n l₀ l c + ·)) = some t := h2
  rw [argument_cover P δ l₀ hc hlt.1, ha, Option.map_some, Option.some.injEq] at h1'
  rw [argument_cover P δ l₀ (arrival_lt hc) hlt.2, hb, Option.map_some, Option.some.injEq] at h2'
  have hmem : (a.arg.rename (slot l.1.inst), b.arg.rename (slot l.2.inst)) ∈ δ.equations P :=
    mem_equations_of_mem_links hl (by simp [argument, ha]) (by simp [argument, hb])
  show Term.subst _ s = Term.subst _ t
  rw [← h1', ← h2', key _ _ _ hlt.1, key _ _ _ hlt.2]
  exact hρ _ hmem

/-- **The cover of a complete interaction is complete**: an occurrence of the cover holds the
literal of the corresponding occurrence of `δ`, whose link has a copy at it. -/
theorem cover_complete {c : Completion} (hcomp : δ.Complete P A c) :
    (δ.cover l₀ n).Complete P A c := by
  rintro ⟨i, p⟩ a ho hreq
  have hlt : i < δ.instances.length * n := by
    have := inst_lt_of_literal_eq_some ho
    rwa [cover_length] at this
  have hN : 0 < δ.instances.length := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.zero_mul] at hlt
    exact Nat.not_lt_zero _ hlt
  have hqc : i / δ.instances.length < n :=
    (Nat.div_lt_iff_lt_mul hN).2 (by rw [Nat.mul_comm]; exact hlt)
  have hm : i % δ.instances.length < δ.instances.length := Nat.mod_lt _ hN
  have hrel : (⟨i % δ.instances.length, p⟩ : Occurrence).relabel
      (δ.instances.length * (i / δ.instances.length) + ·) = ⟨i, p⟩ := by
    simp only [Occurrence.relabel, Occurrence.mk.injEq, and_true]
    exact Nat.div_add_mod i _
  rw [← hrel, literal_cover P δ l₀ hqc hm] at ho
  obtain ⟨l, hl, hol⟩ := mem_endpoints.1 (hcomp _ a ho hreq)
  rw [mem_endpoints]
  rcases hol with h | h
  · refine ⟨coverLink δ.instances.length n l₀ (i / δ.instances.length) l,
      mem_cover_links.2 ⟨_, hqc, l, hl, rfl⟩, Or.inl ?_⟩
    simp only [coverLink]
    rw [← h, hrel]
  · obtain ⟨c', hc', harr⟩ := exists_arrival l₀ l hqc
    refine ⟨coverLink δ.instances.length n l₀ c' l, mem_cover_links.2 ⟨c', hc', l, hl, rfl⟩,
      Or.inr ?_⟩
    simp only [coverLink, harr]
    rw [← h, hrel]

/-- **Covers are accepted**: the cover of degree `n ≥ 1` of an accepted interaction along a link
that is not a bridge is accepted, for every completion. -/
theorem Accepted.cover {c : Completion} (h : δ.Accepted P A c) (hl₀ : l₀ ∈ δ.links)
    (hb : ¬ δ.IsBridge l₀) (hn : 0 < n) : (δ.cover l₀ n).Accepted P A c where
  admissible :=
    { nonempty := cover_nonempty h.admissible hn
      complementary := cover_complementary h.admissible
      disjoint := cover_disjoint h.admissible
      connected := cover_connected h.admissible hl₀ hb }
  solvable := cover_solvable h.admissible h.solvable
  complete := cover_complete h.complete

/-! ## Infinitely many classes -/

/-- **An isomorphism keeps the number of instances.** -/
theorem Iso.instances_length_eq {δ δ' : Interaction ι} (e : Iso δ δ') :
    δ.instances.length = δ'.instances.length :=
  Nat.le_antisymm
    (le_of_injective_below e.toFun e.toFun_lt fun i hi j hj h => by
      rw [← e.left_inv i hi, ← e.left_inv j hj, h])
    (le_of_injective_below e.invFun e.invFun_lt fun i hi j hj h => by
      rw [← e.right_inv i hi, ← e.right_inv j hj, h])

/-- **Covers of different degrees are not isomorphic**: they have different numbers of
instances. -/
theorem cover_not_isomorphic (hN : 0 < δ.instances.length) {n n' : Nat} (hne : n ≠ n') :
    ¬ Isomorphic (δ.cover l₀ n) (δ.cover l₀ n') := fun ⟨e⟩ => by
  have := e.instances_length_eq
  rw [cover_length, cover_length] at this
  exact hne (Nat.eq_of_mul_eq_mul_left hN this)

end Interaction

namespace Execution

variable {ι : Type u} {Symbol : Type v} {P : ι → Clause Symbol} {A : Symbol → Prop}

private theorem le_sum_of_mem {M : List Nat} {x : Nat} (h : x ∈ M) : x ≤ M.sum := by
  induction M with
  | nil => cases h
  | cons y M ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with h | h
    · omega
    · have := ih h
      omega

/-- **Infinitely many classes** (the paper's Fact 2.17, `fact:F3`): if an accepted interaction has
a link that is not a bridge, no list of interactions represents every class. Its covers of degree
`k + 1` are accepted, and a list that represented them would contain interactions with
`N * (k + 1)` instances for every `k`. -/
theorem not_finiteClasses_of_not_isBridge {c : Completion} {δ : Interaction ι}
    (h : δ.Accepted P A c) {l₀ : Link} (hl₀ : l₀ ∈ δ.links) (hb : ¬ δ.IsBridge l₀) :
    ¬ FiniteClasses P A c := by
  rintro ⟨L, hL⟩
  have hN := h.admissible.length_pos
  have hmem : ∀ k, δ.instances.length * (k + 1) ∈ L.map fun δ' => δ'.instances.length := by
    intro k
    obtain ⟨δ', hδ', ⟨e⟩⟩ := hL _ (h.cover hl₀ hb (Nat.succ_pos k))
    rw [← Interaction.cover_length δ l₀, e.instances_length_eq]
    exact List.mem_map.2 ⟨δ', hδ', rfl⟩
  have hle := le_sum_of_mem (hmem (L.map fun δ' => δ'.instances.length).sum)
  have := Nat.le_mul_of_pos_left ((L.map fun δ' => δ'.instances.length).sum + 1) hN
  omega

/-- **With finitely many classes, every accepted interaction is a tree** (the paper's Fact 2.17,
`fact:F3`, its second sentence). -/
theorem isTree_of_finiteClasses {c : Completion} (h : FiniteClasses P A c) {δ : Interaction ι}
    (hδ : δ.Accepted P A c) : δ.IsTree :=
  fun _ hl => Classical.byContradiction fun hb => not_finiteClasses_of_not_isBridge hδ hl hb h

/-- **With finitely many classes, the representative of every class is a tree.** -/
theorem isTree_rep_of_finiteClasses {c : Completion} (h : FiniteClasses P A c)
    (κ : Execution P A c) : (rep P A c κ).IsTree :=
  isTree_of_finiteClasses h (rep_accepted P A c κ)

end Execution

end TranscendentalSyntax
