import TranscendentalSyntax.Interactions.Occurrences
import TranscendentalSyntax.Interactions.Invariance

/-!
# Transferring solutions, resolvents and connectivity between interactions

Facts for comparing two interactions whose occurrences correspond, as an
interaction and its expansion or its contraction do (`Staging/`):

* the `p`-th item of a resolvent comes from the `p`-th unlinked occurrence
  (`getElem?_resolventWith`), so a resolvent has one item per unlinked occurrence
  (`length_resolventWith`);
* a solution of one interaction's equations gives a solution of another's when each
  link of the second has a link of the first whose ends show the same items
  (`link_solved_of_link`, `solves_of_links`);
* two resolvents agree up to the order of their items when the unlinked occurrences
  of one are, up to order, the images of those of the other, each showing the same
  item (`perm_resolventWith_of_unlinked`);
* reachability passes along a map of instance numbers that sends adjacent instances
  to instances that reach each other (`Reaches.lift`).

An item is *shown* under a substitution `ρ` at an occurrence as a resolvent computed
with `ρ` would list it: renamed by its instance, with `ρ` applied (`itemWith`).

No source statement is proved here.
-/

namespace TranscendentalSyntax

universe u u' v

namespace Interaction

open FiniteUnification

variable {ι : Type u} {Symbol : Type v}

/-- An occurrence is unlinked exactly when it names an item and no link joins it. -/
theorem mem_unlinked_iff {P : ι → Clause Symbol} {δ : Interaction ι} {o : Occurrence} :
    o ∈ δ.unlinked P ↔ (∃ x, δ.item P o = some x) ∧ o ∉ δ.endpoints := by
  rw [mem_unlinked, mem_occurrences_iff]

/-- In an admissible interaction, both ends of a link hold literals. -/
theorem Admissible.exists_literal {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} (h : δ.Admissible P A) {o : Occurrence} (ho : o ∈ δ.endpoints) :
    ∃ a, δ.literal P o = some a := by
  obtain ⟨l, hl, rfl | rfl⟩ := mem_endpoints.1 ho
  · obtain ⟨a, -, ha, -⟩ := h.complementary l hl
    exact ⟨a, ha⟩
  · obtain ⟨-, b, -, hb, -⟩ := h.complementary l hl
    exact ⟨b, hb⟩

/-- In an admissible interaction, both ends of a link are occurrences. -/
theorem Admissible.exists_item {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} (h : δ.Admissible P A) {o : Occurrence} (ho : o ∈ δ.endpoints) :
    ∃ x, δ.item P o = some x := by
  obtain ⟨a, ha⟩ := h.exists_literal ho
  exact ⟨_, literal_eq_some.1 ha⟩

/-! ### The items a resolvent shows -/

/-- The item at an occurrence as a resolvent computed with `ρ` shows it: renamed by
its instance, with `ρ` applied. -/
def itemWith (P : ι → Clause Symbol) (δ : Interaction ι) (ρ : Nat → Term Symbol)
    (o : Occurrence) : Option (Item Symbol) :=
  (δ.item P o).map fun x => (x.rename (slot o.inst)).subst ρ

/-- A resolvent lists the items its unlinked occurrences show. -/
theorem resolventWith_eq (P : ι → Clause Symbol) (δ : Interaction ι)
    (μ : Nat → Term Symbol) :
    δ.resolventWith P μ = (δ.unlinked P).filterMap (δ.itemWith P μ) := rfl

/-- Mapping a list by a function that is defined on each of its members keeps one
value per member, in order. -/
private theorem getElem?_filterMap_of_isSome {α β : Type _} (f : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, (f a).isSome) →
      ∀ p : Nat, (l.filterMap f)[p]? = l[p]?.bind f
  | [], _, p => by simp
  | a :: l, h, p => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (by simp))
      have ih := getElem?_filterMap_of_isSome f l (fun a' ha' => h a' (by simp [ha']))
      cases p with
      | zero => simp [hb]
      | succ p => simp [hb, ih p]

/-- Mapping a list by a function that is defined on each of its members keeps one
value per member. -/
private theorem length_filterMap_of_isSome {α β : Type _} (f : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, (f a).isSome) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | a :: l, h => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (by simp))
      have ih := length_filterMap_of_isSome f l (fun a' ha' => h a' (by simp [ha']))
      simp [hb, ih]

/-- The `p`-th item of a resolvent comes from the `p`-th unlinked occurrence. -/
theorem getElem?_resolventWith (P : ι → Clause Symbol) (δ : Interaction ι)
    (μ : Nat → Term Symbol) (p : Nat) :
    (δ.resolventWith P μ)[p]? = (δ.unlinked P)[p]?.bind (δ.itemWith P μ) := by
  apply getElem?_filterMap_of_isSome
  intro o ho
  obtain ⟨x, hx⟩ := (mem_unlinked_iff.1 ho).1
  simp [hx]

/-- A resolvent has one item for each unlinked occurrence. -/
theorem length_resolventWith (P : ι → Clause Symbol) (δ : Interaction ι)
    (μ : Nat → Term Symbol) : (δ.resolventWith P μ).length = (δ.unlinked P).length := by
  apply length_filterMap_of_isSome
  intro o ho
  obtain ⟨x, hx⟩ := (mem_unlinked_iff.1 ho).1
  simp [hx]

/-! ### Solutions along links -/

/-- The argument at an occurrence, with a substitution applied, read off the item that
a resolvent computed with that substitution shows there. -/
theorem argument_map_subst (P : ι → Clause Symbol) (δ : Interaction ι)
    (ρ : Nat → Term Symbol) (o : Occurrence) :
    (δ.argument P o).map (Term.subst ρ) =
      (δ.itemWith P ρ o).bind fun x => x.literal?.map Literal.arg := by
  unfold argument itemWith literal
  cases δ.item P o with
  | none => rfl
  | some x =>
      cases x with
      | term t => rfl
      | literal a => simp [Item.rename, Item.subst, Literal.subst, Term.rename]

/-- A substitution solves an interaction's equations exactly when it unifies the
arguments at the ends of each link. -/
theorem solves_equations_iff {P : ι → Clause Symbol} {δ : Interaction ι}
    {ρ : Nat → Term Symbol} :
    Solves (δ.equations P) ρ ↔ ∀ l ∈ δ.links, ∀ s t, δ.argument P l.1 = some s →
      δ.argument P l.2 = some t → s.subst ρ = t.subst ρ := by
  constructor
  · intro h l hl s t hs ht
    exact h (s, t) (mem_equations.2 ⟨l, hl, hs, ht⟩)
  · intro h e he
    obtain ⟨l, hl, hs, ht⟩ := mem_equations.1 he
    exact h l hl e.1 e.2 hs ht

/-- The equation of a link `l₂` of `δ₂` is solved by `ρ₂` when a link `l₁` of `δ₁`,
whose ends show under `ρ₁` the items that the ends of `l₂` show under `ρ₂`, has its
equation solved by `ρ₁`. -/
theorem link_solved_of_link {ι₂ : Type u'} {P₁ : ι → Clause Symbol}
    {P₂ : ι₂ → Clause Symbol} {δ₁ : Interaction ι} {δ₂ : Interaction ι₂}
    {ρ₁ ρ₂ : Nat → Term Symbol} {l₁ l₂ : Link}
    (h₁ : ∀ s t, δ₁.argument P₁ l₁.1 = some s → δ₁.argument P₁ l₁.2 = some t →
      s.subst ρ₁ = t.subst ρ₁)
    (e₁ : δ₂.itemWith P₂ ρ₂ l₂.1 = δ₁.itemWith P₁ ρ₁ l₁.1)
    (e₂ : δ₂.itemWith P₂ ρ₂ l₂.2 = δ₁.itemWith P₁ ρ₁ l₁.2) :
    ∀ s t, δ₂.argument P₂ l₂.1 = some s → δ₂.argument P₂ l₂.2 = some t →
      s.subst ρ₂ = t.subst ρ₂ := by
  have key : ∀ (o o' : Occurrence) (s : Term Symbol),
      δ₂.itemWith P₂ ρ₂ o = δ₁.itemWith P₁ ρ₁ o' → δ₂.argument P₂ o = some s →
      ∃ s', δ₁.argument P₁ o' = some s' ∧ s'.subst ρ₁ = s.subst ρ₂ := by
    intro o o' s heq hs
    have h2 := argument_map_subst P₂ δ₂ ρ₂ o
    have h1 := argument_map_subst P₁ δ₁ ρ₁ o'
    rw [heq, ← h1, hs] at h2
    cases hs' : δ₁.argument P₁ o' with
    | none => rw [hs'] at h2; cases h2
    | some s' =>
        rw [hs'] at h2
        exact ⟨s', rfl, (Option.some.inj h2).symm⟩
  intro s t hs ht
  obtain ⟨s', hs', es⟩ := key _ _ s e₁ hs
  obtain ⟨t', ht', et⟩ := key _ _ t e₂ ht
  rw [← es, ← et]
  exact h₁ s' t' hs' ht'

/-- A solution transfers along links whose ends show the same items: if each link of
`δ₂` has a link of `δ₁` whose ends show, under `ρ₁`, the items that its own ends show
under `ρ₂`, and `ρ₁` solves `δ₁`, then `ρ₂` solves `δ₂`. -/
theorem solves_of_links {ι₂ : Type u'} {P₁ : ι → Clause Symbol} {P₂ : ι₂ → Clause Symbol}
    {δ₁ : Interaction ι} {δ₂ : Interaction ι₂} {ρ₁ ρ₂ : Nat → Term Symbol}
    (h₁ : Solves (δ₁.equations P₁) ρ₁)
    (h : ∀ l ∈ δ₂.links, ∃ l' ∈ δ₁.links, δ₂.itemWith P₂ ρ₂ l.1 = δ₁.itemWith P₁ ρ₁ l'.1 ∧
      δ₂.itemWith P₂ ρ₂ l.2 = δ₁.itemWith P₁ ρ₁ l'.2) :
    Solves (δ₂.equations P₂) ρ₂ := by
  refine solves_equations_iff.2 fun l hl => ?_
  obtain ⟨l', hl', e1, e2⟩ := h l hl
  exact link_solved_of_link (solves_equations_iff.1 h₁ l' hl') e1 e2

/-! ### Resolvents along unlinked occurrences -/

/-- Mapping a list by two functions that agree on its members. -/
private theorem filterMap_congr_mem {α β : Type _} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
      rw [List.filterMap_cons, List.filterMap_cons, h a (by simp),
        filterMap_congr_mem (fun a' ha' => h a' (by simp [ha']))]

/-- Two resolvents agree up to the order of their items when the unlinked occurrences
of one are, up to order, the images of the unlinked occurrences of the other, each
showing the same item. -/
theorem perm_resolventWith_of_unlinked {ι₂ : Type u'} {P₁ : ι → Clause Symbol}
    {P₂ : ι₂ → Clause Symbol} {δ₁ : Interaction ι} {δ₂ : Interaction ι₂}
    {ρ₁ ρ₂ : Nat → Term Symbol} (f : Occurrence → Occurrence)
    (hperm : (δ₂.unlinked P₂).Perm ((δ₁.unlinked P₁).map f))
    (hitem : ∀ o ∈ δ₁.unlinked P₁, δ₂.itemWith P₂ ρ₂ (f o) = δ₁.itemWith P₁ ρ₁ o) :
    (δ₂.resolventWith P₂ ρ₂).Perm (δ₁.resolventWith P₁ ρ₁) := by
  rw [resolventWith_eq, resolventWith_eq]
  refine (hperm.filterMap _).trans ?_
  rw [List.filterMap_map]
  exact List.Perm.of_eq (filterMap_congr_mem hitem)

/-! ### Connectivity -/

/-- A map of instance numbers that sends adjacent instances to instances that reach
each other sends reachable instances to reachable instances. -/
theorem Reaches.lift {ι₂ : Type u'} {δ : Interaction ι} {δ' : Interaction ι₂}
    (f : Nat → Nat) (hf : ∀ n m, δ.Adjacent n m → δ'.Reaches (f n) (f m)) {a b : Nat}
    (h : δ.Reaches a b) : δ'.Reaches (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | tail _ hadj ih => exact ih.trans (hf _ _ hadj)

end Interaction

end TranscendentalSyntax
