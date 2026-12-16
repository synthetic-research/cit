import TranscendentalSyntax.Interactions.Connectivity
import TranscendentalSyntax.Interactions.Occurrences

/-!
# Bridges and trees

The links of an interaction make a multigraph on its instances, with one edge for each link.
This module removes a link, and defines bridges and trees.

* `Interaction.removeLink δ l` is `δ` without the link `l`: the same instances, and every link
  other than `l`. The links of an admissible interaction are distinct, so this removes one link.
* A *bridge* (`Interaction.IsBridge`) is a link whose removal leaves some instance unreachable
  from instance `0`. A *tree* (`Interaction.IsTree`) is an interaction all of whose links are
  bridges.
* In a connected interaction, a link is a bridge exactly when its two ends cannot be joined
  without it (`Interaction.not_isBridge_iff`). So a loop, a link between two positions of one
  instance, is not a bridge (`Interaction.not_isBridge_of_loop`), and neither is either of two
  parallel links (`Interaction.not_isBridge_of_parallel`). A connected tree has neither
  (`Interaction.IsTree.not_loop`, `Interaction.IsTree.not_parallel`).
* Disjoint links: when no occurrence is in two links, the ends of each link differ and no two
  links share an end (`Interaction.endpoints_nodup_iff`), so the first end of a link is never the
  second end of a link (`Interaction.fst_ne_snd`). The link at an occurrence is then unique
  (`Interaction.link_eq_of_mem`, in `Interactions/Occurrences.lean`).
* Walks (`Interaction.IsWalk`): every reachable instance is reached by a walk
  (`Interaction.Reaches.exists_walk`). In a connected tree, a walk that never comes straight back
  visits no instance twice (`Interaction.IsWalk.ne_of_isTree`), so in an admissible tree it is
  shorter than the number of instances (`Interaction.IsWalk.lt_length_of_isTree`).
* Counting: an injective map from the numbers below `a` to those below `b` has `a ≤ b`
  (`le_of_injective_below`).

Sources. The paper's Fact 2.17 (`fact:F3`, item F34) and Lemma 4.11 (`lem:rigidity`, item F40)
speak of a diagram whose multigraph is a tree, "no cycle, no loop and no parallel edges". On a
connected multigraph this is the condition that every edge is a bridge, which is the reading
here; ES2022 requires the multigraph of a diagram to be connected (Definition 2.16). The old
library read it the same way, as no edge on a cycle (`FiniteMultigraph.OnCycle`: a walk that
does not use the edge joins its ends), which is the negation of `not_isBridge_iff`'s right side.
The non-backtracking walk lemma is the old `FiniteMultigraph.VertexWalk.ne_of_not_onCycle`,
restated for interactions.
-/

namespace TranscendentalSyntax

universe u v

/-- **An injective map from the numbers below `a` to the numbers below `b` has `a ≤ b`.** -/
theorem le_of_injective_below {a b : Nat} (f : Nat → Nat) (hf : ∀ i < a, f i < b)
    (hinj : ∀ i < a, ∀ j < a, f i = f j → i = j) : a ≤ b := by
  have hnodup : ((List.range a).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro i j hi hj hij hfij
    exact hij (hinj i (List.mem_range.1 hi) j (List.mem_range.1 hj) hfij)
  have hsub : (List.range a).map f ⊆ List.range b := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact List.mem_range.2 (hf i (List.mem_range.1 hi))
  simpa using hnodup.length_le_of_subset hsub

namespace Interaction

variable {ι : Type u} {Symbol : Type v}

/-! ## Removing a link -/

/-- The interaction without the link `l`: the same instances, and every link other than `l`. The
links of an admissible interaction are distinct, so this removes one link. -/
def removeLink (δ : Interaction ι) (l : Link) : Interaction ι where
  instances := δ.instances
  links := δ.links.filter fun l' => l' ≠ l

@[simp] theorem removeLink_instances (δ : Interaction ι) (l : Link) :
    (δ.removeLink l).instances = δ.instances := rfl

theorem mem_removeLink_links {δ : Interaction ι} {l l' : Link} :
    l' ∈ (δ.removeLink l).links ↔ l' ∈ δ.links ∧ l' ≠ l := by
  simp [removeLink]

theorem adjacent_removeLink {δ : Interaction ι} {l : Link} {a b : Nat} :
    (δ.removeLink l).Adjacent a b ↔ ∃ l' ∈ δ.links, l' ≠ l ∧
      ((l'.1.inst = a ∧ l'.2.inst = b) ∨ (l'.1.inst = b ∧ l'.2.inst = a)) := by
  constructor
  · rintro ⟨l', hl', h⟩
    obtain ⟨hl', hne⟩ := mem_removeLink_links.1 hl'
    exact ⟨l', hl', hne, h⟩
  · rintro ⟨l', hl', hne, h⟩
    exact ⟨l', mem_removeLink_links.2 ⟨hl', hne⟩, h⟩

/-! ## Bridges and trees -/

/-- A **bridge**: a link whose removal leaves some instance unreachable from instance `0`. -/
def IsBridge (δ : Interaction ι) (l : Link) : Prop :=
  l ∈ δ.links ∧ ∃ n < δ.instances.length, ¬ (δ.removeLink l).Reaches 0 n

/-- A **tree**: an interaction all of whose links are bridges. -/
def IsTree (δ : Interaction ι) : Prop :=
  ∀ l ∈ δ.links, δ.IsBridge l

/-- If the ends of `l` are joined without `l`, every instance reached from another is reached
without `l`: each use of `l` is replaced by the other way round. -/
theorem Reaches.removeLink_of_reaches {δ : Interaction ι} {l : Link}
    (h : (δ.removeLink l).Reaches l.1.inst l.2.inst) {a b : Nat} (hab : δ.Reaches a b) :
    (δ.removeLink l).Reaches a b := by
  induction hab with
  | refl => exact .refl _
  | tail _ hadj ih =>
    obtain ⟨l', hl', hj⟩ := hadj
    by_cases he : l' = l
    · rw [he] at hj
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1 h2
        exact ih.trans h
      · subst h1 h2
        exact ih.trans h.symm
    · exact ih.tail ⟨l', mem_removeLink_links.2 ⟨hl', he⟩, hj⟩

/-- **In a connected interaction, a link whose ends are joined without it is not a bridge.** -/
theorem not_isBridge_of_reaches {δ : Interaction ι} {l : Link}
    (hc : ∀ n < δ.instances.length, δ.Reaches 0 n)
    (h : (δ.removeLink l).Reaches l.1.inst l.2.inst) : ¬ δ.IsBridge l :=
  fun ⟨_, n, hn, hr⟩ => hr (Reaches.removeLink_of_reaches h (hc n hn))

/-- **Without a link that is not a bridge, every instance is still reached from instance `0`.** -/
theorem reaches_removeLink_of_not_isBridge {δ : Interaction ι} {l : Link} (hl : l ∈ δ.links)
    (h : ¬ δ.IsBridge l) : ∀ n < δ.instances.length, (δ.removeLink l).Reaches 0 n :=
  fun n hn => Classical.byContradiction fun hr => h ⟨hl, n, hn, hr⟩

/-- **In a connected interaction, a link is not a bridge exactly when its ends are joined
without it.** -/
theorem not_isBridge_iff {δ : Interaction ι} {l : Link}
    (hc : ∀ n < δ.instances.length, δ.Reaches 0 n) (hl : l ∈ δ.links)
    (h₁ : l.1.inst < δ.instances.length) (h₂ : l.2.inst < δ.instances.length) :
    ¬ δ.IsBridge l ↔ (δ.removeLink l).Reaches l.1.inst l.2.inst := by
  constructor
  · intro h
    have hr := reaches_removeLink_of_not_isBridge hl h
    exact (hr _ h₁).symm.trans (hr _ h₂)
  · exact not_isBridge_of_reaches hc

/-- **A loop is not a bridge**: in a connected interaction, a link between two positions of one
instance is not a bridge. -/
theorem not_isBridge_of_loop {δ : Interaction ι} {l : Link}
    (hc : ∀ n < δ.instances.length, δ.Reaches 0 n) (h : l.1.inst = l.2.inst) :
    ¬ δ.IsBridge l :=
  not_isBridge_of_reaches hc (by rw [h]; exact .refl _)

/-- **Parallel links are not bridges**: in a connected interaction, a link `l` is not a bridge
when another link `l'` joins the same two instances. -/
theorem not_isBridge_of_parallel {δ : Interaction ι} {l l' : Link}
    (hc : ∀ n < δ.instances.length, δ.Reaches 0 n) (hl' : l' ∈ δ.links) (hne : l' ≠ l)
    (h : (l'.1.inst = l.1.inst ∧ l'.2.inst = l.2.inst) ∨
      (l'.1.inst = l.2.inst ∧ l'.2.inst = l.1.inst)) :
    ¬ δ.IsBridge l :=
  not_isBridge_of_reaches hc (.single (adjacent_removeLink.2 ⟨l', hl', hne, h⟩))

/-- **A connected tree has no loop.** -/
theorem IsTree.not_loop {δ : Interaction ι} (ht : δ.IsTree)
    (hc : ∀ n < δ.instances.length, δ.Reaches 0 n) {l : Link} (hl : l ∈ δ.links) :
    l.1.inst ≠ l.2.inst :=
  fun h => not_isBridge_of_loop hc h (ht l hl)

/-- **A connected tree has no parallel links.** -/
theorem IsTree.not_parallel {δ : Interaction ι} (ht : δ.IsTree)
    (hc : ∀ n < δ.instances.length, δ.Reaches 0 n) {l l' : Link} (hl : l ∈ δ.links)
    (hl' : l' ∈ δ.links) (hne : l' ≠ l) :
    ¬ ((l'.1.inst = l.1.inst ∧ l'.2.inst = l.2.inst) ∨
      (l'.1.inst = l.2.inst ∧ l'.2.inst = l.1.inst)) :=
  fun h => not_isBridge_of_parallel hc hl' hne h (ht l hl)

/-! ## Disjoint links -/

/-- **Links are disjoint** when no occurrence is in two links and no link joins an occurrence to
itself: the ends of each link differ, and any two links have no end in common. -/
theorem endpoints_nodup_iff {δ : Interaction ι} :
    δ.endpoints.Nodup ↔ (∀ l ∈ δ.links, l.1 ≠ l.2) ∧
      δ.links.Pairwise fun l l' => l.1 ≠ l'.1 ∧ l.1 ≠ l'.2 ∧ l.2 ≠ l'.1 ∧ l.2 ≠ l'.2 := by
  unfold endpoints
  rw [List.Nodup, List.pairwise_flatMap]
  simp only [List.pairwise_pair, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, and_assoc]

/-- **The first end of a link is never the second end of a link**, when links are disjoint: the
two links would be one link (`link_eq_of_mem`), whose ends differ. -/
theorem fst_ne_snd {δ : Interaction ι} (h : δ.endpoints.Nodup) {l l' : Link}
    (hl : l ∈ δ.links) (hl' : l' ∈ δ.links) : l.1 ≠ l'.2 := fun e => by
  have hll : l = l' := link_eq_of_mem h hl hl' (Or.inl rfl) (Or.inr e)
  subst hll
  exact (endpoints_nodup_iff.1 h).1 l hl e

/-! ## Links of admissible interactions -/

/-- **The ends of each link of an admissible interaction are instances.** -/
theorem Admissible.inst_lt_of_mem_links {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} (hδ : δ.Admissible P A) {l : Link} (hl : l ∈ δ.links) :
    l.1.inst < δ.instances.length ∧ l.2.inst < δ.instances.length :=
  ⟨hδ.inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩),
    hδ.inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩)⟩

theorem Admissible.adjacent_lt {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} (hδ : δ.Admissible P A) {a b : Nat} (h : δ.Adjacent a b) :
    a < δ.instances.length ∧ b < δ.instances.length := by
  obtain ⟨l, hl, hj⟩ := h
  have := hδ.inst_lt_of_mem_links hl
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem Admissible.length_pos {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} (hδ : δ.Admissible P A) : 0 < δ.instances.length :=
  List.length_pos_iff.2 hδ.nonempty

/-! ## Walks -/

/-- A **walk** of length `d` through the instances `x 0, …, x d`: each is adjacent to the next. -/
def IsWalk (δ : Interaction ι) (x : Nat → Nat) (d : Nat) : Prop :=
  ∀ i < d, δ.Adjacent (x i) (x (i + 1))

/-- **A reachable instance is reached by a walk.** -/
theorem Reaches.exists_walk {δ : Interaction ι} {a b : Nat} (h : δ.Reaches a b) :
    ∃ d x, x 0 = a ∧ x d = b ∧ δ.IsWalk x d := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @tail m k _ hadj ih =>
    obtain ⟨d, x, h0, hd, hw⟩ := ih
    refine ⟨d + 1, fun i => if i ≤ d then x i else k, ?_, ?_, ?_⟩
    · simp only [Nat.zero_le, ↓reduceIte, h0]
    · simp only [show ¬ d + 1 ≤ d by omega, ↓reduceIte]
    · intro i hi
      by_cases hid : i < d
      · simp only [show i ≤ d by omega, show i + 1 ≤ d by omega, ↓reduceIte]
        exact hw i hid
      · have hid : i = d := by omega
        subst hid
        simp only [Nat.le_refl, show ¬ i + 1 ≤ i by omega, ↓reduceIte, hd]
        exact hadj

/-- **The instances of a walk of positive length in an admissible interaction are instances.** -/
theorem IsWalk.lt_length {P : ι → Clause Symbol} {A : Symbol → Prop} {δ : Interaction ι}
    (hδ : δ.Admissible P A) {x : Nat → Nat} {d : Nat} (hw : δ.IsWalk x d) (hd : 0 < d)
    {i : Nat} (hi : i ≤ d) : x i < δ.instances.length := by
  by_cases h : i < d
  · exact (hδ.adjacent_lt (hw i h)).1
  · have h' := (hδ.adjacent_lt (hw (i - 1) (by omega))).2
    rwa [show i - 1 + 1 = i by omega] at h'

/-- **In a tree, a walk that never comes straight back visits no instance twice.** By strong
induction on the distance between two visits. Visits one step apart would make the link between
them a loop, and visits two steps apart a return. Further apart, the walk between them joins the
ends of the link of the first step without that link, since it visits no instance twice in
between, so that link would not be a bridge. -/
theorem IsWalk.ne_of_isTree {δ : Interaction ι} (hc : ∀ n < δ.instances.length, δ.Reaches 0 n)
    (ht : δ.IsTree) {x : Nat → Nat} {d : Nat} (hw : δ.IsWalk x d)
    (hr : ∀ i, i + 2 ≤ d → x i ≠ x (i + 2)) :
    ∀ k i, i + k + 1 ≤ d → x i ≠ x (i + k + 1) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hle heq
    obtain ⟨l₀, hl₀, h₀⟩ := hw i (by omega)
    match k, ih, hle, heq with
    | 0, _, _, heq =>
      apply not_isBridge_of_loop hc ?_ (ht l₀ hl₀)
      rcases h₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact heq
      · rw [h1, h2]; exact heq.symm
    | 1, _, hle, heq => exact hr i (by omega) heq
    | k + 2, ih, hle, heq =>
      -- the walk from `x (i + 1)` on does not use `l₀`
      have avoid : ∀ m, m ≤ k + 2 → (δ.removeLink l₀).Reaches (x (i + 1)) (x (i + 1 + m)) := by
        intro m
        induction m with
        | zero => intro _; exact .refl _
        | succ m ihm =>
          intro hm
          obtain ⟨l, hl, hj⟩ := hw (i + 1 + m) (by omega)
          have hne : l ≠ l₀ := by
            intro hll
            rw [hll] at hj
            -- the ends of `l₀` are `x i` and `x (i + 1)`, and also `x p` and `x (p + 1)`
            have key : x (i + 1 + m) = x i ∨
                (x (i + 1 + m) = x (i + 1) ∧ x (i + 1 + m + 1) = x i) := by
              rcases h₀ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hj with ⟨b1, b2⟩ | ⟨b1, b2⟩
              · exact Or.inl (b1.symm.trans a1)
              · exact Or.inr ⟨b2.symm.trans a2, b1.symm.trans a1⟩
              · exact Or.inr ⟨b1.symm.trans a1, b2.symm.trans a2⟩
              · exact Or.inl (b2.symm.trans a2)
            rcases key with hk | ⟨hk1, hk2⟩
            · have := ih m (by omega) i (by omega)
              rw [show i + m + 1 = i + 1 + m by omega] at this
              exact this hk.symm
            · cases m with
              | zero =>
                apply hr i (by omega)
                rw [show i + 2 = i + 1 + 0 + 1 by omega]
                exact hk2.symm
              | succ m =>
                have := ih m (by omega) (i + 1) (by omega)
                rw [show i + 1 + m + 1 = i + 1 + (m + 1) by omega] at this
                exact this hk1.symm
          refine (ihm (by omega)).tail (adjacent_removeLink.2 ⟨l, hl, hne, ?_⟩)
          rw [show i + 1 + (m + 1) = i + 1 + m + 1 by omega]
          exact hj
      have hcyc : (δ.removeLink l₀).Reaches (x (i + 1)) (x i) := by
        have := avoid (k + 2) (Nat.le_refl _)
        rwa [show i + 1 + (k + 2) = i + (k + 2) + 1 by omega, ← heq] at this
      apply not_isBridge_of_reaches hc ?_ (ht l₀ hl₀)
      rcases h₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hcyc.symm
      · rw [h1, h2]; exact hcyc

/-- **In an admissible tree, a walk that never comes straight back is shorter than the number of
instances**: its `d + 1` visits are to different instances. -/
theorem IsWalk.lt_length_of_isTree {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} (hδ : δ.Admissible P A) (ht : δ.IsTree) {x : Nat → Nat} {d : Nat}
    (hw : δ.IsWalk x d) (hr : ∀ i, i + 2 ≤ d → x i ≠ x (i + 2)) : d < δ.instances.length := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · rw [hd]; exact hδ.length_pos
  have hne := hw.ne_of_isTree hδ.connected ht hr
  have := le_of_injective_below x (a := d + 1) (fun i hi => hw.lt_length hδ hd (by omega))
    fun i hi j hj hij => by
      rcases Nat.lt_trichotomy i j with h | h | h
      · have := hne (j - i - 1) i (by omega)
        rw [show i + (j - i - 1) + 1 = j by omega] at this
        exact absurd hij this
      · exact h
      · have := hne (i - j - 1) j (by omega)
        rw [show j + (i - j - 1) + 1 = i by omega] at this
        exact absurd hij.symm this
  omega

end Interaction

end TranscendentalSyntax
