import TranscendentalSyntax.Interactions.Interaction

/-!
# Occurrences, items and endpoints

Facts about the occurrences of an interaction that later modules use:

* the item at an occurrence exists exactly when the occurrence is listed by
  `Interaction.occurrences`, and then its instance exists (`mem_occurrences_iff`,
  `inst_lt_of_item_eq_some`);
* the list of occurrences, and so the list of unlinked occurrences, has no repetition
  (`occurrences_nodup`, `unlinked_nodup`);
* counting the occurrences whose item has a property is counting, instance by instance, the
  items of the clauses with that property (`countP_occurrences`);
* when no occurrence is in two links, the link at an occurrence is unique (`link_eq_of_mem`);
* an end of a link is linked to some occurrence (`exists_linked_of_mem_endpoints`), and to only
  one when no occurrence is in two links (`Linked.eq_of_linked`);
* the links of an admissible interaction name existing instances
  (`Admissible.inst_lt_of_mem_endpoints`).

No source statement is proved here.
-/

namespace TranscendentalSyntax

universe u v

namespace Interaction

variable {ι : Type u} {Symbol : Type v}

section Items

variable {P : ι → Clause Symbol} {δ : Interaction ι} {o : Occurrence}

theorem item_eq_some {x : Item Symbol} :
    δ.item P o = some x ↔ ∃ i, δ.instances[o.inst]? = some i ∧ (P i)[o.pos]? = some x := by
  simp [item, Option.bind_eq_some_iff]

theorem literal_eq_some {a : Literal Symbol} :
    δ.literal P o = some a ↔ δ.item P o = some (.literal a) := by
  unfold literal
  cases δ.item P o with
  | none => simp
  | some x => cases x <;> simp [Item.literal?]

theorem inst_lt_of_item_eq_some {x : Item Symbol} (h : δ.item P o = some x) :
    o.inst < δ.instances.length := by
  obtain ⟨i, hi, -⟩ := item_eq_some.mp h
  exact (List.getElem?_eq_some_iff.mp hi).1

theorem inst_lt_of_literal_eq_some {a : Literal Symbol} (h : δ.literal P o = some a) :
    o.inst < δ.instances.length :=
  inst_lt_of_item_eq_some (literal_eq_some.mp h)

end Items

section Endpoints

variable {δ : Interaction ι} {o o' : Occurrence}

theorem mem_endpoints : o ∈ δ.endpoints ↔ ∃ l ∈ δ.links, o = l.1 ∨ o = l.2 := by
  simp only [endpoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

theorem Linked.left_mem_endpoints (h : δ.Linked o o') : o ∈ δ.endpoints := by
  rcases h with h | h
  · exact mem_endpoints.mpr ⟨_, h, Or.inl rfl⟩
  · exact mem_endpoints.mpr ⟨_, h, Or.inr rfl⟩

theorem Linked.right_mem_endpoints (h : δ.Linked o o') : o' ∈ δ.endpoints :=
  h.symm.left_mem_endpoints

private theorem link_eq_of_nodup :
    ∀ {L : List Link}, (L.flatMap fun l => [l.1, l.2]).Nodup → ∀ {l l' : Link}, l ∈ L →
      l' ∈ L → ∀ {o : Occurrence}, (o = l.1 ∨ o = l.2) → (o = l'.1 ∨ o = l'.2) → l = l'
  | [], _, _, _, hl, _, _, _, _ => absurd hl List.not_mem_nil
  | x :: L, hnd, l, l', hl, hl', o, ho, ho' => by
      have hx : x.1 ∉ L.flatMap (fun l => [l.1, l.2]) ∧ x.2 ∉ L.flatMap (fun l => [l.1, l.2]) ∧
          (L.flatMap fun l => [l.1, l.2]).Nodup := by
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
          List.mem_cons, not_or] at hnd
        exact ⟨hnd.1.2, hnd.2.1, hnd.2.2⟩
      have hin : ∀ {m : Link}, m ∈ L → ∀ {p : Occurrence}, (p = m.1 ∨ p = m.2) →
          p ∈ L.flatMap (fun l => [l.1, l.2]) := by
        intro m hm p hp
        refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
        rcases hp with rfl | rfl <;> simp
      rcases List.mem_cons.mp hl with rfl | hlL <;> rcases List.mem_cons.mp hl' with rfl | hlL'
      · rfl
      · rcases ho with rfl | rfl
        · exact absurd (hin hlL' ho') hx.1
        · exact absurd (hin hlL' ho') hx.2.1
      · rcases ho' with rfl | rfl
        · exact absurd (hin hlL ho) hx.1
        · exact absurd (hin hlL ho) hx.2.1
      · exact link_eq_of_nodup hx.2.2 hlL hlL' ho ho'

/-- The links of an admissible interaction name existing instances. -/
theorem Admissible.inst_lt_of_mem_endpoints {P : ι → Clause Symbol} {A : Symbol → Prop}
    (h : δ.Admissible P A) (ho : o ∈ δ.endpoints) : o.inst < δ.instances.length := by
  obtain ⟨l, hl, ho⟩ := mem_endpoints.mp ho
  obtain ⟨a, b, ha, hb, -⟩ := h.complementary l hl
  rcases ho with rfl | rfl
  · exact inst_lt_of_literal_eq_some ha
  · exact inst_lt_of_literal_eq_some hb

/-- When no occurrence is in two links, two links at one occurrence are the same link. -/
theorem link_eq_of_mem (hnd : δ.endpoints.Nodup) {l l' : Link} (hl : l ∈ δ.links)
    (hl' : l' ∈ δ.links) (ho : o = l.1 ∨ o = l.2) (ho' : o = l'.1 ∨ o = l'.2) : l = l' :=
  link_eq_of_nodup hnd hl hl' ho ho'

end Endpoints

section Occurrences

variable {P : ι → Clause Symbol} {δ : Interaction ι} {o : Occurrence}

/-- The occurrences of instance `n`. -/
private def occurrencesAt (P : ι → Clause Symbol) (δ : Interaction ι) (n : Nat) :
    List Occurrence :=
  (δ.instances[n]?).elim [] fun i => (List.range (P i).length).map fun k => ⟨n, k⟩

private theorem occurrences_eq :
    δ.occurrences P = (List.range δ.instances.length).flatMap (occurrencesAt P δ) := by
  unfold occurrences occurrencesAt
  congr 1
  funext n
  split <;> simp_all

private theorem mem_occurrencesAt {n : Nat} :
    o ∈ occurrencesAt P δ n ↔
      o.inst = n ∧ ∃ i, δ.instances[n]? = some i ∧ o.pos < (P i).length := by
  unfold occurrencesAt
  cases h : δ.instances[n]? with
  | none => simp
  | some i =>
      simp only [Option.elim_some, List.mem_map, List.mem_range, Option.some.injEq,
        exists_eq_left']
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨rfl, hk⟩
      · rintro ⟨hn, hk⟩
        exact ⟨o.pos, hk, by cases o; simp_all⟩

theorem mem_occurrences :
    o ∈ δ.occurrences P ↔ ∃ i, δ.instances[o.inst]? = some i ∧ o.pos < (P i).length := by
  rw [occurrences_eq, List.mem_flatMap]
  constructor
  · rintro ⟨n, -, hn⟩
    obtain ⟨rfl, h⟩ := mem_occurrencesAt.mp hn
    exact h
  · rintro ⟨i, hi, hk⟩
    refine ⟨o.inst, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1, ?_⟩
    exact mem_occurrencesAt.mpr ⟨rfl, i, hi, hk⟩

/-- The occurrences of an interaction are the occurrences that hold an item. -/
theorem mem_occurrences_iff : o ∈ δ.occurrences P ↔ ∃ x, δ.item P o = some x := by
  rw [mem_occurrences]
  constructor
  · rintro ⟨i, hi, hk⟩
    exact ⟨(P i)[o.pos], item_eq_some.mpr ⟨i, hi, List.getElem?_eq_getElem hk⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨i, hi, hk⟩ := item_eq_some.mp hx
    exact ⟨i, hi, (List.getElem?_eq_some_iff.mp hk).1⟩

theorem mem_occurrences_of_item_eq_some {x : Item Symbol} (h : δ.item P o = some x) :
    o ∈ δ.occurrences P :=
  mem_occurrences_iff.mpr ⟨x, h⟩

theorem inst_lt_of_mem_occurrences (h : o ∈ δ.occurrences P) : o.inst < δ.instances.length := by
  obtain ⟨x, hx⟩ := mem_occurrences_iff.mp h
  exact inst_lt_of_item_eq_some hx

theorem occurrences_nodup : (δ.occurrences P).Nodup := by
  rw [occurrences_eq, List.Nodup, List.pairwise_flatMap]
  constructor
  · intro n _
    unfold occurrencesAt
    cases δ.instances[n]? with
    | none => exact List.Pairwise.nil
    | some i =>
        refine List.pairwise_map.mpr ?_
        exact List.nodup_range.imp fun h e => h (congrArg Occurrence.pos e)
  · refine List.nodup_range.imp ?_
    intro n m hnm x hx y hy hxy
    have hx' := (mem_occurrencesAt.mp hx).1
    have hy' := (mem_occurrencesAt.mp hy).1
    exact hnm (hx'.symm.trans ((congrArg Occurrence.inst hxy).trans hy'))

theorem mem_unlinked : o ∈ δ.unlinked P ↔ o ∈ δ.occurrences P ∧ o ∉ δ.endpoints := by
  simp [unlinked, List.mem_filter]

theorem unlinked_nodup : (δ.unlinked P).Nodup :=
  occurrences_nodup.sublist List.filter_sublist

theorem inst_lt_of_mem_unlinked (h : o ∈ δ.unlinked P) : o.inst < δ.instances.length :=
  inst_lt_of_mem_occurrences (mem_unlinked.mp h).1

private theorem map_getElem?_range {α : Type _} :
    ∀ (l : List α), (List.range l.length).map (fun n => l[n]?) = l.map some
  | [] => rfl
  | x :: l => by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Function.comp_def, List.getElem?_cons_succ, List.getElem?_cons_zero,
        map_getElem?_range l, List.map_cons]

private theorem countP_range_getElem? (l : List (Item Symbol)) (g : Item Symbol → Bool) :
    (List.range l.length).countP (fun k => (l[k]?).any g) = l.countP g := by
  have h := congrArg (List.countP (Option.any g)) (map_getElem?_range l)
  simp only [List.countP_map] at h
  exact h

private theorem countP_occurrencesAt (g : Item Symbol → Bool) (n : Nat) :
    (occurrencesAt P δ n).countP (fun o => (δ.item P o).any g) =
      (δ.instances[n]?).elim 0 fun i => (P i).countP g := by
  unfold occurrencesAt
  cases h : δ.instances[n]? with
  | none => simp
  | some i =>
      simp only [Option.elim_some, List.countP_map]
      rw [← countP_range_getElem? (P i) g]
      apply List.countP_congr
      intro k _
      simp [item, h]

/-- Counting the occurrences whose item has a property, instance by instance. -/
theorem countP_occurrences (g : Item Symbol → Bool) :
    (δ.occurrences P).countP (fun o => (δ.item P o).any g) =
      (δ.instances.map fun i => (P i).countP g).sum := by
  rw [occurrences_eq, List.countP_flatMap]
  have hstep : (List.range δ.instances.length).map
      (List.countP (fun o => (δ.item P o).any g) ∘ occurrencesAt P δ) =
      ((List.range δ.instances.length).map fun n => δ.instances[n]?).map
        fun c => c.elim 0 fun i => (P i).countP g := by
    rw [List.map_map]
    exact List.map_congr_left fun n _ => countP_occurrencesAt g n
  rw [hstep, map_getElem?_range, List.map_map]
  rfl

end Occurrences

/-! ## Links at an occurrence -/

/-- **An end of a link is linked to some occurrence.** -/
theorem exists_linked_of_mem_endpoints {δ : Interaction ι} {o : Occurrence}
    (h : o ∈ δ.endpoints) : ∃ o', δ.Linked o o' := by
  obtain ⟨l, hl, rfl | rfl⟩ := mem_endpoints.1 h
  · exact ⟨l.2, Or.inl hl⟩
  · exact ⟨l.1, Or.inr hl⟩

/-- **With disjoint links, an occurrence is linked to at most one occurrence.** -/
theorem Linked.eq_of_linked {δ : Interaction ι} (hnd : δ.endpoints.Nodup) {o o₁ o₂ : Occurrence}
    (h₁ : δ.Linked o o₁) (h₂ : δ.Linked o o₂) : o₁ = o₂ := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact (Prod.mk.inj (link_eq_of_mem hnd h₁ h₂ (Or.inl rfl) (Or.inl rfl))).2
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj (link_eq_of_mem hnd h₁ h₂ (Or.inl rfl) (Or.inr rfl))
    exact e₂.trans e₁
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj (link_eq_of_mem hnd h₁ h₂ (Or.inr rfl) (Or.inl rfl))
    exact e₁.trans e₂
  · exact (Prod.mk.inj (link_eq_of_mem hnd h₁ h₂ (Or.inr rfl) (Or.inr rfl))).1

end Interaction

end TranscendentalSyntax
