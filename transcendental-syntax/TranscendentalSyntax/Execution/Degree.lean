import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Interactions.Occurrences
import TranscendentalSyntax.Interactions.Connectivity

/-!
# Degrees of instances

The *degree* of an instance of an interaction is the number of link ends at it; a link from an
instance to itself counts twice (`Interaction.degree`). This module collects what degrees say
about the shape of an interaction, as the examples need them.

* **Linked literals.** An occurrence is a link end exactly when a link joins it to an occurrence
  (`mem_endpoints_iff_linked`). In a complete interaction every required literal is linked
  (`Complete.exists_linked`), and in an admissible one every link end holds a literal with a
  complementary literal in the programme (`Admissible.hasPartner_of_mem_endpoints`).
* **Degrees.** The degree of an instance is the sum, over the links, of their ends at it
  (`degree_eq_sum`). When no occurrence is in two links, an instance at which every link end is one
  occurrence has degree at most one (`degree_le_one_of_eq`), and an instance with no link end has
  degree zero.
* **Small interactions.** In an admissible interaction every instance has positive degree as soon
  as there are two instances (`Admissible.degree_pos`). If every instance has degree at most one,
  the interaction is a single instance with no link, or two instances joined by a single link
  (`Admissible.shape_of_degree_le_one`).
* **Bounds.** The degree is at most the number of positions its link ends can take
  (`degree_le_length`).
* **Centres.** If every link joins an instance in a set `S` to one outside it, and every instance
  outside `S` has degree at most one, then everything reachable from an instance in `S` is adjacent
  to it (`reaches_of_centre`), and a connected interaction has at most one instance in `S`
  (`eq_of_centre`).

No source states these results. ES2022's diagrams are graph homomorphisms from non-empty finite
connected multigraphs (Definition 2.16); `degree` is the degree of a vertex of the multigraph of an
interaction, a link from an instance to itself counting twice.
-/

namespace TranscendentalSyntax

universe u v

namespace Interaction

variable {ι : Type u} {Symbol : Type v}

/-! ## Linked literals -/

theorem mem_endpoints_iff_linked {δ : Interaction ι} {o : Occurrence} :
    o ∈ δ.endpoints ↔ ∃ o', δ.Linked o o' := by
  constructor
  · intro h
    obtain ⟨l, hl, rfl | rfl⟩ := mem_endpoints.1 h
    · exact ⟨l.2, Or.inl hl⟩
    · exact ⟨l.1, Or.inr hl⟩
  · rintro ⟨o', h⟩
    exact h.left_mem_endpoints

/-- **In a complete interaction, every required literal is linked.** -/
theorem Complete.exists_linked {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion}
    {δ : Interaction ι} (h : δ.Complete P A c) {o : Occurrence} {a : Literal Symbol}
    (ho : δ.literal P o = some a) (hreq : c.Requires P A a) : ∃ o', δ.Linked o o' :=
  mem_endpoints_iff_linked.1 (h o a ho hreq)

/-- In an admissible interaction, a link end holds a literal whose symbol is selected and which is
complementary to a literal of the programme. -/
theorem Admissible.hasPartner_of_mem_endpoints {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} (h : δ.Admissible P A) {o : Occurrence} (ho : o ∈ δ.endpoints) :
    ∃ a, δ.literal P o = some a ∧ A a.symbol ∧ HasPartner P a := by
  obtain ⟨l, hl, hlo⟩ := mem_endpoints.1 ho
  obtain ⟨a, b, ha, hb, hA, hab⟩ := h.complementary l hl
  have partner : ∀ {o' : Occurrence} {b : Literal Symbol}, δ.literal P o' = some b →
      ∀ {a : Literal Symbol}, a.Complementary b → HasPartner P a := by
    intro o' b hb a hab
    obtain ⟨i, -, hk⟩ := item_eq_some.1 (literal_eq_some.1 hb)
    exact ⟨i, o'.pos, b, hk, hab⟩
  rcases hlo with rfl | rfl
  · exact ⟨a, ha, hA, partner hb hab⟩
  · refine ⟨b, hb, hab.2.1 ▸ hA, partner ha hab.symm⟩

/-! ## Degrees -/

/-- The number of ends of a link at instance `n`: two for a link from `n` to itself, one for a
link with one end at `n`, and zero otherwise. -/
def endsAt (n : Nat) (l : Link) : Nat :=
  (if l.1.inst = n then 1 else 0) + (if l.2.inst = n then 1 else 0)

/-- The degree of instance `n`: the number of link ends at it. -/
def degree (δ : Interaction ι) (n : Nat) : Nat :=
  δ.endpoints.countP fun o => o.inst = n

/-- The degree of an instance is the sum, over the links, of their ends at it. -/
theorem degree_eq_sum (δ : Interaction ι) (n : Nat) :
    δ.degree n = (δ.links.map (endsAt n)).sum := by
  unfold degree endpoints
  rw [List.countP_flatMap]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp, endsAt, List.countP_cons, List.countP_nil, decide_eq_true_eq]
  split <;> split <;> rfl

private theorem le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

private theorem add_le_sum_map {α : Type _} (f : α → Nat) :
    ∀ {L : List α} {x y : α}, x ∈ L → y ∈ L → x ≠ y → f x + f y ≤ (L.map f).sum
  | [], _, _, hx, _, _ => absurd hx List.not_mem_nil
  | z :: L, x, y, hx, hy, hne => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · exact absurd rfl hne
    · have := le_sum_of_mem (List.mem_map_of_mem (f := f) hy')
      omega
    · have := le_sum_of_mem (List.mem_map_of_mem (f := f) hx')
      omega
    · have := add_le_sum_map f hx' hy' hne
      omega

theorem endsAt_le_degree {δ : Interaction ι} {l : Link} (hl : l ∈ δ.links) (n : Nat) :
    endsAt n l ≤ δ.degree n := by
  rw [degree_eq_sum]
  exact le_sum_of_mem (List.mem_map_of_mem hl)

/-- Two different links with ends at an instance give it degree at least two. -/
theorem add_endsAt_le_degree {δ : Interaction ι} {l l' : Link} (hl : l ∈ δ.links)
    (hl' : l' ∈ δ.links) (hne : l ≠ l') (n : Nat) :
    endsAt n l + endsAt n l' ≤ δ.degree n := by
  rw [degree_eq_sum]
  exact add_le_sum_map (endsAt n) hl hl' hne

theorem endsAt_pos_iff {n : Nat} {l : Link} : 0 < endsAt n l ↔ l.1.inst = n ∨ l.2.inst = n := by
  unfold endsAt
  by_cases h₁ : l.1.inst = n <;> by_cases h₂ : l.2.inst = n <;> simp [h₁, h₂]

/-- When an instance has degree at most one, at most one link has an end at it, and that link has
only one end at it. -/
theorem link_eq_of_degree_le_one {δ : Interaction ι} {n : Nat} (hdeg : δ.degree n ≤ 1)
    {l l' : Link} (hl : l ∈ δ.links) (hl' : l' ∈ δ.links) (hn : 0 < endsAt n l)
    (hn' : 0 < endsAt n l') : l = l' :=
  Classical.byContradiction fun hne => by
    have := add_endsAt_le_degree hl hl' hne n
    omega

theorem endsAt_eq_one_of_degree_le_one {δ : Interaction ι} {n : Nat} (hdeg : δ.degree n ≤ 1)
    {l : Link} (hl : l ∈ δ.links) (hn : 0 < endsAt n l) : endsAt n l = 1 := by
  have := endsAt_le_degree hl n
  omega

/-- An instance has degree zero when no link end is at it. -/
theorem degree_eq_zero {δ : Interaction ι} {n : Nat} (h : ∀ o ∈ δ.endpoints, o.inst ≠ n) :
    δ.degree n = 0 := by
  unfold degree
  rw [List.countP_eq_zero]
  intro o ho
  simpa using h o ho

/-- When no occurrence is in two links, an instance at which every link end is one occurrence has
degree at most one. -/
theorem degree_le_one_of_eq {δ : Interaction ι} (hnd : δ.endpoints.Nodup) {n : Nat}
    {o₀ : Occurrence} (h : ∀ o ∈ δ.endpoints, o.inst = n → o = o₀) : δ.degree n ≤ 1 := by
  unfold degree
  rw [List.countP_eq_length_filter]
  have hsub : δ.endpoints.filter (fun o => decide (o.inst = n)) ⊆ [o₀] := by
    intro o ho
    obtain ⟨hmem, hn⟩ := List.mem_filter.1 ho
    simp [h o hmem (by simpa using hn)]
  exact (hnd.sublist List.filter_sublist).length_le_of_subset hsub

private theorem nodup_map_on {α : Type _} {β : Type _} {f : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hf, h => by
    rw [List.map_cons, List.nodup_cons]
    rw [List.nodup_cons] at h
    refine ⟨fun hm => ?_, nodup_map_on (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)) h.2⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.1 hm
    exact h.1 (hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfb ▸ hb)

/-- When no occurrence is in two links, the degree of an instance is at most the number of
positions that its link ends can take. -/
theorem degree_le_length {δ : Interaction ι} (hnd : δ.endpoints.Nodup) {n : Nat} {ks : List Nat}
    (h : ∀ o ∈ δ.endpoints, o.inst = n → o.pos ∈ ks) : δ.degree n ≤ ks.length := by
  unfold degree
  rw [List.countP_eq_length_filter]
  have hF : (δ.endpoints.filter fun o => decide (o.inst = n)).Nodup :=
    hnd.sublist List.filter_sublist
  have hmap := nodup_map_on (f := Occurrence.pos) (fun x hx y hy hxy => by
    have hx' := (List.mem_filter.1 hx).2
    have hy' := (List.mem_filter.1 hy).2
    cases x
    cases y
    simp_all) hF
  have hle := hmap.length_le_of_subset (l₂ := ks) fun k hk => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hk
    obtain ⟨hmem, hn⟩ := List.mem_filter.1 ho
    exact h o hmem (by simpa using hn)
  simpa using hle

/-- In an admissible interaction no link end is at an instance that does not exist. -/
theorem Admissible.degree_eq_zero_of_le {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} (h : δ.Admissible P A) {n : Nat} (hn : δ.instances.length ≤ n) :
    δ.degree n = 0 :=
  degree_eq_zero fun o ho hon => by
    have := h.inst_lt_of_mem_endpoints ho
    omega

theorem length_endpoints (δ : Interaction ι) : δ.endpoints.length = 2 * δ.links.length := by
  unfold endpoints
  induction δ.links with
  | nil => rfl
  | cons l L ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

/-! ## Small interactions -/

/-- **Instances of positive degree.** In an admissible interaction with two instances or more,
every instance is at the end of some link. -/
theorem Admissible.degree_pos {P : ι → Clause Symbol} {A : Symbol → Prop} {δ : Interaction ι}
    (h : δ.Admissible P A) (hlen : 2 ≤ δ.instances.length) {n : Nat}
    (hn : n < δ.instances.length) : 0 < δ.degree n := by
  -- some other instance `m` is reachable from `n`, and the path leaves `n` by a link
  obtain ⟨m, hm, hmn⟩ : ∃ m, m < δ.instances.length ∧ m ≠ n :=
    if h0 : n = 0 then ⟨1, hlen, by omega⟩ else ⟨0, by omega, fun e => h0 e.symm⟩
  have hreach : δ.Reaches n m := (h.connected n hn).symm.trans (h.connected m hm)
  obtain ⟨l, hl, hcross⟩ := hreach.exists_crossing (S := fun k => k = n) rfl hmn
  have hends : 0 < endsAt n l := by
    rcases hcross with ⟨h₁, -⟩ | ⟨h₂, -⟩
    · exact endsAt_pos_iff.2 (Or.inl h₁)
    · exact endsAt_pos_iff.2 (Or.inr h₂)
  exact Nat.lt_of_lt_of_le hends (endsAt_le_degree hl n)

/-- An admissible interaction with an instance of degree zero has a single instance. -/
theorem Admissible.length_eq_one_of_degree_eq_zero {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} (h : δ.Admissible P A) {n : Nat} (hn : n < δ.instances.length)
    (hdeg : δ.degree n = 0) : δ.instances.length = 1 := by
  have hpos : 0 < δ.instances.length := by omega
  refine Classical.byContradiction fun hne => ?_
  have := h.degree_pos (by omega) hn
  omega

/-- When every instance has degree at most one, every instance reachable from instance `0` is `0`
or adjacent to it. -/
theorem reaches_zero_of_degree_le_one {δ : Interaction ι} (hdeg : ∀ n, δ.degree n ≤ 1)
    {k : Nat} (h : δ.Reaches 0 k) : k = 0 ∨ δ.Adjacent 0 k := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail j k _ hjk ih =>
    rcases ih with rfl | h0j
    · exact Or.inr hjk
    · -- the link from `0` to `j` is the only link at `j`, so `k` is `0`
      obtain ⟨l₁, hl₁, h₁⟩ := h0j
      obtain ⟨l₂, hl₂, h₂⟩ := hjk
      have e₁ : 0 < endsAt j l₁ := by
        rcases h₁ with ⟨-, h⟩ | ⟨h, -⟩
        · exact endsAt_pos_iff.2 (Or.inr h)
        · exact endsAt_pos_iff.2 (Or.inl h)
      have e₂ : 0 < endsAt j l₂ := by
        rcases h₂ with ⟨h, -⟩ | ⟨-, h⟩
        · exact endsAt_pos_iff.2 (Or.inl h)
        · exact endsAt_pos_iff.2 (Or.inr h)
      have heq := link_eq_of_degree_le_one (hdeg j) hl₁ hl₂ e₁ e₂
      subst heq
      have hone := endsAt_eq_one_of_degree_le_one (hdeg j) hl₁ e₁
      left
      unfold endsAt at hone
      rcases h₁ with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h₂ with ⟨c, d⟩ | ⟨c, d⟩ <;> simp_all

/-- When every instance has degree at most one, instance `0` is adjacent to at most one instance. -/
theorem adjacent_zero_unique {δ : Interaction ι} (hdeg : ∀ n, δ.degree n ≤ 1) {m m' : Nat}
    (h : δ.Adjacent 0 m) (h' : δ.Adjacent 0 m') : m = m' := by
  obtain ⟨l, hl, h₁⟩ := h
  obtain ⟨l', hl', h₂⟩ := h'
  have e : 0 < endsAt 0 l := by
    rcases h₁ with ⟨h, -⟩ | ⟨-, h⟩
    · exact endsAt_pos_iff.2 (Or.inl h)
    · exact endsAt_pos_iff.2 (Or.inr h)
  have e' : 0 < endsAt 0 l' := by
    rcases h₂ with ⟨h, -⟩ | ⟨-, h⟩
    · exact endsAt_pos_iff.2 (Or.inl h)
    · exact endsAt_pos_iff.2 (Or.inr h)
  have heq := link_eq_of_degree_le_one (hdeg 0) hl hl' e e'
  subst heq
  have hone := endsAt_eq_one_of_degree_le_one (hdeg 0) hl e
  unfold endsAt at hone
  rcases h₁ with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h₂ with ⟨c, d⟩ | ⟨c, d⟩ <;> simp_all

/-- **Small interactions.** An admissible interaction whose instances all have degree at most one
is a single instance with no link, or two instances joined by a single link. -/
theorem Admissible.shape_of_degree_le_one {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} (h : δ.Admissible P A)
    (hdeg : ∀ n < δ.instances.length, δ.degree n ≤ 1) :
    (δ.instances.length = 1 ∧ δ.links = []) ∨
      (δ.instances.length = 2 ∧ ∃ l, δ.links = [l] ∧
        ((l.1.inst = 0 ∧ l.2.inst = 1) ∨ (l.1.inst = 1 ∧ l.2.inst = 0))) := by
  have hdeg' : ∀ n, δ.degree n ≤ 1 := by
    intro n
    rcases Nat.lt_or_ge n δ.instances.length with hn | hn
    · exact hdeg n hn
    · rw [h.degree_eq_zero_of_le hn]
      exact Nat.zero_le 1
  have hpos : 0 < δ.instances.length := List.length_pos_iff.2 h.nonempty
  -- every instance is `0` or the one instance adjacent to `0`
  have hle : δ.instances.length ≤ 2 := by
    refine Classical.byContradiction fun hgt => ?_
    have h1 := reaches_zero_of_degree_le_one hdeg' (h.connected 1 (by omega))
    have h2 := reaches_zero_of_degree_le_one hdeg' (h.connected 2 (by omega))
    rcases h1 with h1 | h1
    · omega
    rcases h2 with h2 | h2
    · omega
    have := adjacent_zero_unique hdeg' h1 h2
    omega
  -- every link end is at instance `0` or `1`, so the degrees count all link ends
  have hends : ∀ o ∈ δ.endpoints, o.inst < δ.instances.length :=
    fun o ho => h.inst_lt_of_mem_endpoints ho
  have hcount : δ.endpoints.length ≤ δ.degree 0 + δ.degree 1 := by
    unfold degree
    have key : ∀ L : List Occurrence, (∀ o ∈ L, o.inst < 2) →
        L.length ≤ L.countP (fun o => o.inst = 0) + L.countP (fun o => o.inst = 1) := by
      intro L hL
      induction L with
      | nil => simp
      | cons o L ih =>
        have ho := hL o List.mem_cons_self
        have := ih fun o' ho' => hL o' (List.mem_cons_of_mem o ho')
        simp only [List.length_cons, List.countP_cons, decide_eq_true_eq]
        split <;> split <;> omega
    exact key _ fun o ho => by have := hends o ho; omega
  have hlinks : δ.links.length ≤ 1 := by
    have := length_endpoints δ
    have := hdeg' 0
    have := hdeg' 1
    omega
  rcases Nat.lt_or_ge δ.instances.length 2 with hlt | hge
  · -- one instance: a link would have both ends at it
    left
    refine ⟨by omega, ?_⟩
    cases hL : δ.links with
    | nil => rfl
    | cons l L =>
      have hl : l ∈ δ.links := by rw [hL]; exact List.mem_cons_self
      have e1 := hends l.1 (mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩)
      have e2 := hends l.2 (mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩)
      have h1 : l.1.inst = 0 := by omega
      have h2 : l.2.inst = 0 := by omega
      have := endsAt_le_degree hl 0
      have := hdeg' 0
      have htwo : endsAt 0 l = 2 := by simp [endsAt, h1, h2]
      omega
  · -- two instances: the link from `0` to `1` is the only link
    right
    refine ⟨by omega, ?_⟩
    rcases reaches_zero_of_degree_le_one hdeg' (h.connected 1 (by omega)) with h1 | ⟨l, hl, hl01⟩
    · omega
    refine ⟨l, ?_, hl01⟩
    cases hL : δ.links with
    | nil => rw [hL] at hl; cases hl
    | cons l' L =>
      rw [hL] at hlinks hl
      cases L with
      | cons _ _ => simp at hlinks
      | nil =>
        rw [List.mem_singleton] at hl
        rw [hl]

/-! ## Centres -/

/-- **Centres.** Suppose that every link joins an instance in `S` to an instance outside `S`, and
that every instance outside `S` has degree at most one. Then an instance reachable from an instance
`n` in `S` is `n` itself or an instance outside `S` adjacent to `n`. -/
theorem reaches_of_centre {δ : Interaction ι} {S : Nat → Prop}
    (hlink : ∀ l ∈ δ.links, (S l.1.inst ∧ ¬ S l.2.inst) ∨ (S l.2.inst ∧ ¬ S l.1.inst))
    (hdeg : ∀ n, ¬ S n → δ.degree n ≤ 1) {n k : Nat} (hn : S n) (h : δ.Reaches n k) :
    k = n ∨ (¬ S k ∧ δ.Adjacent n k) := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail j k _ hjk ih =>
    rcases ih with rfl | ⟨hj, l₁, hl₁, h₁⟩
    · obtain ⟨l, hl, hjk'⟩ := hjk
      right
      refine ⟨?_, l, hl, hjk'⟩
      rcases hjk' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hlink l hl with ⟨c, d⟩ | ⟨c, d⟩ <;> simp_all
    · obtain ⟨l₂, hl₂, h₂⟩ := hjk
      have e₁ : 0 < endsAt j l₁ := by
        rcases h₁ with ⟨-, h⟩ | ⟨h, -⟩
        · exact endsAt_pos_iff.2 (Or.inr h)
        · exact endsAt_pos_iff.2 (Or.inl h)
      have e₂ : 0 < endsAt j l₂ := by
        rcases h₂ with ⟨h, -⟩ | ⟨-, h⟩
        · exact endsAt_pos_iff.2 (Or.inl h)
        · exact endsAt_pos_iff.2 (Or.inr h)
      have heq := link_eq_of_degree_le_one (hdeg j hj) hl₁ hl₂ e₁ e₂
      subst heq
      left
      rcases h₁ with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h₂ with ⟨c, d⟩ | ⟨c, d⟩ <;> simp_all

/-- In a connected interaction shaped as in `reaches_of_centre`, at most one instance is in `S`. -/
theorem eq_of_centre {δ : Interaction ι} {S : Nat → Prop}
    (hlink : ∀ l ∈ δ.links, (S l.1.inst ∧ ¬ S l.2.inst) ∨ (S l.2.inst ∧ ¬ S l.1.inst))
    (hdeg : ∀ n, ¬ S n → δ.degree n ≤ 1)
    (hconn : ∀ n < δ.instances.length, δ.Reaches 0 n) {n m : Nat}
    (hn : n < δ.instances.length) (hm : m < δ.instances.length) (hSn : S n) (hSm : S m) :
    n = m := by
  rcases reaches_of_centre hlink hdeg hSn ((hconn n hn).symm.trans (hconn m hm)) with h | ⟨h, -⟩
  · exact h.symm
  · exact absurd hSm h

end Interaction

end TranscendentalSyntax
