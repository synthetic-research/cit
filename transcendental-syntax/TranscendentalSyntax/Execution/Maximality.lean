import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Interactions.Occurrences
import TranscendentalSyntax.Interactions.Connectivity

/-!
# Structural maximality

One interaction extends another by instances and links. An *embedding* of `δ` into `δ'`
(`Interaction.Embedding`) is an injective map of instance numbers that preserves the family index
of each instance and carries each link of `δ` to a link of `δ'`, positions included. `δ'`
*strictly extends* `δ` (`Interaction.StrictlyExtends`) when some embedding of `δ` into `δ'` misses
an instance of `δ'`, or misses a link of `δ'`: the link is not the image of a link of `δ`.

**Theorem** (`complete_maximal_iff`). An interaction `δ` admissible on `A` is complete for
structural maximality (`Completion.maximal`) exactly when no interaction admissible on `A`
strictly extends it.

* (→) If `δ'` strictly extends `δ`, then by connectivity some link of `δ'` joins the image of an
  occurrence that is unlinked in `δ` to another occurrence (`StrictlyExtends.exists_link`). The
  literal there has a complementary literal in the programme, so it is required, and it is
  unlinked: `δ` is not complete.
* (←) If a required occurrence `o` is unlinked, its literal is complementary to the literal at
  position `k` of some clause `i`. A fresh instance of `i`, linked from `o` at position `k`, is a
  strict extension (`addLink`).

The order ignores solvability, hence *structurally* maximal. `Examples/Execution/Instantiation.lean` gives a
solvable interaction that no solvable interaction strictly extends, and that is still not
complete for `Completion.maximal`.

Sources. This is the paper's Fact 2.10 (`fact:sat`, item F32): "A ray-injective diagram over Φ is
saturated if and only if none of its free ports is linkable in Φ". Saturation is ES2022's
Definition 2.19, maximality for its order `⊑`, which the paper takes among ray-injective diagrams
(Definition 2.9, `def:saturated`). Here an interaction admissible on `A` is a ray-injective
diagram, an unlinked occurrence is a free port, and a required literal under
`Completion.maximal` is a linkable one.
-/

namespace TranscendentalSyntax

universe u v

theorem Occurrence.relabel_id (o : Occurrence) : o.relabel id = o := by
  cases o
  rfl

namespace Interaction

variable {ι : Type u} {Symbol : Type v}

/-- An embedding of `δ` into `δ'`: an injective map of instance numbers that preserves the family
index of each instance and carries each link of `δ` to a link of `δ'`, positions included. -/
structure Embedding (δ δ' : Interaction ι) where
  toFun : Nat → Nat
  toFun_lt : ∀ n < δ.instances.length, toFun n < δ'.instances.length
  injective : ∀ n < δ.instances.length, ∀ m < δ.instances.length, toFun n = toFun m → n = m
  label : ∀ n < δ.instances.length, δ'.instances[toFun n]? = δ.instances[n]?
  links_map : ∀ l ∈ δ.links, δ'.Linked (l.1.relabel toFun) (l.2.relabel toFun)

/-- The link `l'` is the image of a link of `δ` under the map `f` of instance numbers, in one
order or the other. -/
def LinkImage (δ : Interaction ι) (f : Nat → Nat) (l' : Link) : Prop :=
  ∃ l ∈ δ.links, (l.1.relabel f = l'.1 ∧ l.2.relabel f = l'.2) ∨
    (l.1.relabel f = l'.2 ∧ l.2.relabel f = l'.1)

/-- `δ'` strictly extends `δ`: some embedding of `δ` into `δ'` misses an instance of `δ'`, or a
link of `δ'` is not the image of a link of `δ`. -/
def StrictlyExtends (δ' δ : Interaction ι) : Prop :=
  ∃ f : Embedding δ δ',
    (∃ m < δ'.instances.length, ∀ n < δ.instances.length, f.toFun n ≠ m) ∨
      ∃ l' ∈ δ'.links, ¬ δ.LinkImage f.toFun l'

namespace Embedding

variable {δ δ' : Interaction ι} (f : Embedding δ δ') (P : ι → Clause Symbol)

/-- An embedding carries occurrences to occurrences: the item at an occurrence is the item at
its image. -/
theorem item_relabel {o : Occurrence} (ho : o.inst < δ.instances.length) :
    δ'.item P (o.relabel f.toFun) = δ.item P o := by
  simp only [item, Occurrence.relabel_inst, Occurrence.relabel_pos, f.label o.inst ho]

theorem literal_relabel {o : Occurrence} (ho : o.inst < δ.instances.length) :
    δ'.literal P (o.relabel f.toFun) = δ.literal P o := by
  simp only [literal, f.item_relabel P ho]

end Embedding

/-- The two ends of a link of an admissible interaction hold complementary literals, whose
symbol is selected. -/
theorem Admissible.linked {P : ι → Clause Symbol} {A : Symbol → Prop} {δ : Interaction ι}
    (h : δ.Admissible P A) {o o' : Occurrence} (hl : δ.Linked o o') :
    ∃ a b, δ.literal P o = some a ∧ δ.literal P o' = some b ∧ A a.symbol ∧ a.Complementary b := by
  rcases hl with hl | hl
  · exact h.complementary _ hl
  · obtain ⟨a, b, ha, hb, hA, hab⟩ := h.complementary _ hl
    exact ⟨b, a, hb, ha, hab.2.1 ▸ hA, hab.symm⟩

/-- If an admissible interaction strictly extends another admissible one, then along some
embedding a link of the larger joins the image of an occurrence that is unlinked in the smaller
to another occurrence. -/
theorem StrictlyExtends.exists_link {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ δ' : Interaction ι} (hδ : δ.Admissible P A) (hδ' : δ'.Admissible P A)
    (h : δ'.StrictlyExtends δ) :
    ∃ f : Embedding δ δ', ∃ o : Occurrence, o.inst < δ.instances.length ∧ o ∉ δ.endpoints ∧
      ∃ o', δ'.Linked (o.relabel f.toFun) o' := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, ?_⟩
  let S : Nat → Prop := fun m => ∃ n < δ.instances.length, f.toFun n = m
  have hpos : 0 < δ.instances.length := List.length_pos_iff.mpr hδ.nonempty
  -- The ends of the image of a link of `δ` are in the image of `f`.
  have himage : ∀ l', δ.LinkImage f.toFun l' → S l'.1.inst ∧ S l'.2.inst := by
    rintro l' ⟨l, hl, h⟩
    obtain ⟨a, b, ha, hb, -⟩ := hδ.complementary l hl
    have h₁ := inst_lt_of_literal_eq_some ha
    have h₂ := inst_lt_of_literal_eq_some hb
    rcases h with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact ⟨⟨_, h₁, congrArg Occurrence.inst e₁⟩, ⟨_, h₂, congrArg Occurrence.inst e₂⟩⟩
    · exact ⟨⟨_, h₂, congrArg Occurrence.inst e₂⟩, ⟨_, h₁, congrArg Occurrence.inst e₁⟩⟩
  -- A link of `δ'` that is not an image and has an end in the image of `f`.
  have hcross : ∀ m < δ'.instances.length, ¬ S m →
      ∃ l' ∈ δ'.links, ¬ δ.LinkImage f.toFun l' ∧ (S l'.1.inst ∨ S l'.2.inst) := by
    intro m hm hS
    have hr : δ'.Reaches (f.toFun 0) m :=
      (hδ'.connected _ (f.toFun_lt 0 hpos)).symm.trans (hδ'.connected m hm)
    obtain ⟨l', hl', hc⟩ := hr.exists_crossing (S := S) ⟨0, hpos, rfl⟩ hS
    refine ⟨l', hl', fun himg => ?_, ?_⟩
    · have := himage l' himg
      rcases hc with ⟨-, h⟩ | ⟨-, h⟩
      · exact h this.2
      · exact h this.1
    · rcases hc with ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr h
  have hlink : ∃ l' ∈ δ'.links, ¬ δ.LinkImage f.toFun l' ∧ (S l'.1.inst ∨ S l'.2.inst) := by
    rcases hf with ⟨m, hm, hmiss⟩ | ⟨l', hl', hnot⟩
    · exact hcross m hm fun ⟨n, hn, e⟩ => hmiss n hn e
    · by_cases hS : S l'.1.inst ∨ S l'.2.inst
      · exact ⟨l', hl', hnot, hS⟩
      · obtain ⟨a, -, ha, -⟩ := hδ'.complementary l' hl'
        exact hcross _ (inst_lt_of_literal_eq_some ha) fun h => hS (Or.inl h)
  obtain ⟨l', hl', hnot, hS⟩ := hlink
  -- The end of `l'` in the image is the image of an unlinked occurrence of `δ`.
  have hend : ∀ e₁ e₂ : Occurrence, δ'.Linked e₁ e₂ → (e₁ = l'.1 ∨ e₁ = l'.2) → S e₁.inst →
      ∃ o : Occurrence, o.inst < δ.instances.length ∧ o ∉ δ.endpoints ∧
        ∃ o', δ'.Linked (o.relabel f.toFun) o' := by
    rintro e₁ e₂ hlinked he₁ ⟨n, hn, hfn⟩
    have hrel : (⟨n, e₁.pos⟩ : Occurrence).relabel f.toFun = e₁ := by
      cases e₁
      simp_all [Occurrence.relabel]
    refine ⟨⟨n, e₁.pos⟩, hn, fun hmem => hnot ?_, e₂, hrel ▸ hlinked⟩
    obtain ⟨l, hl, hol⟩ := mem_endpoints.mp hmem
    have hll' : ∀ l'' ∈ δ'.links, (e₁ = l''.1 ∨ e₁ = l''.2) → l'' = l' := fun l'' hl'' he =>
      link_eq_of_mem hδ'.disjoint hl'' hl' he he₁
    have hfo : ∀ x : Occurrence, (⟨n, e₁.pos⟩ : Occurrence) = x → e₁ = x.relabel f.toFun :=
      fun x hx => by rw [← hx, hrel]
    refine ⟨l, hl, ?_⟩
    rcases f.links_map l hl with hfl | hfl
    · have heq := hll' _ hfl (by
        rcases hol with h | h
        · exact Or.inl (hfo _ h)
        · exact Or.inr (hfo _ h))
      subst heq
      exact Or.inl ⟨rfl, rfl⟩
    · have heq := hll' _ hfl (by
        rcases hol with h | h
        · exact Or.inr (hfo _ h)
        · exact Or.inl (hfo _ h))
      subst heq
      exact Or.inr ⟨rfl, rfl⟩
  rcases hS with h | h
  · exact hend l'.1 l'.2 (Or.inl hl') (Or.inl rfl) h
  · exact hend l'.2 l'.1 (Or.inr hl') (Or.inr rfl) h

/-- `δ` with a fresh instance of index `i`, linked from `o` at position `k`. -/
def addLink (δ : Interaction ι) (i : ι) (o : Occurrence) (k : Nat) : Interaction ι :=
  ⟨δ.instances ++ [i], δ.links ++ [(o, ⟨δ.instances.length, k⟩)]⟩

section AddLink

variable {P : ι → Clause Symbol} {A : Symbol → Prop} {δ : Interaction ι} {i : ι}
  {o : Occurrence} {k : Nat}

theorem addLink_instances_length :
    (δ.addLink i o k).instances.length = δ.instances.length + 1 := by
  simp [addLink]

theorem addLink_getElem?_of_lt {n : Nat} (hn : n < δ.instances.length) :
    (δ.addLink i o k).instances[n]? = δ.instances[n]? :=
  List.getElem?_append_left hn

theorem addLink_literal_of_lt {o' : Occurrence} (ho' : o'.inst < δ.instances.length) :
    (δ.addLink i o k).literal P o' = δ.literal P o' := by
  simp only [literal, item, addLink_getElem?_of_lt ho']

theorem addLink_literal_new :
    (δ.addLink i o k).literal P ⟨δ.instances.length, k⟩ = ((P i)[k]?).bind Item.literal? := by
  simp [literal, item, addLink]

/-- Adding a link from an unlinked literal to a fresh instance of a clause with a complementary
literal keeps an interaction admissible. -/
theorem addLink_admissible (h : δ.Admissible P A) {a b : Literal Symbol}
    (ha : δ.literal P o = some a) (hunl : o ∉ δ.endpoints)
    (hb : (P i)[k]? = some (.literal b)) (hA : A a.symbol) (hab : a.Complementary b) :
    (δ.addLink i o k).Admissible P A := by
  have ho := inst_lt_of_literal_eq_some ha
  have hsub : ∀ l ∈ δ.links, l ∈ (δ.addLink i o k).links := fun l hl =>
    List.mem_append_left _ hl
  have hnew : (o, (⟨δ.instances.length, k⟩ : Occurrence)) ∈ (δ.addLink i o k).links :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  refine ⟨by simp [addLink], ?_, ?_, ?_⟩
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨a', b', ha', hb', hA', hab'⟩ := h.complementary l hl
      refine ⟨a', b', ?_, ?_, hA', hab'⟩
      · rw [addLink_literal_of_lt (inst_lt_of_literal_eq_some ha')]
        exact ha'
      · rw [addLink_literal_of_lt (inst_lt_of_literal_eq_some hb')]
        exact hb'
    · rw [List.mem_singleton] at hl
      subst hl
      refine ⟨a, b, ?_, ?_, hA, hab⟩
      · rw [addLink_literal_of_lt ho]
        exact ha
      · rw [addLink_literal_new, hb]
        rfl
  · have hend : (δ.addLink i o k).endpoints =
        δ.endpoints ++ [o, (⟨δ.instances.length, k⟩ : Occurrence)] := by
      simp [addLink, endpoints]
    rw [hend, List.nodup_append]
    refine ⟨h.disjoint, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true]
      intro heq
      rw [heq] at ho
      exact Nat.lt_irrefl _ ho
    · intro x hx y hy hxy
      subst hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hunl hx
      · exact Nat.lt_irrefl _ (h.inst_lt_of_mem_endpoints hx)
  · intro n hn
    rw [addLink_instances_length] at hn
    rcases Nat.lt_or_ge n δ.instances.length with hlt | hge
    · exact (h.connected n hlt).mono hsub
    · have hn' : n = δ.instances.length := by omega
      subst hn'
      exact .tail ((h.connected o.inst ho).mono hsub) ⟨_, hnew, Or.inl ⟨rfl, rfl⟩⟩

/-- The interaction with the added link strictly extends the original: the identity embedding
misses the fresh instance. -/
theorem addLink_strictlyExtends : (δ.addLink i o k).StrictlyExtends δ := by
  refine ⟨⟨id, ?_, ?_, ?_, ?_⟩, Or.inl ⟨δ.instances.length, ?_, ?_⟩⟩
  · intro n hn
    rw [addLink_instances_length]
    exact Nat.lt_succ_of_lt hn
  · intro n _ m _ h
    exact h
  · intro n hn
    exact addLink_getElem?_of_lt hn
  · intro l hl
    left
    rw [Occurrence.relabel_id, Occurrence.relabel_id]
    exact List.mem_append_left _ hl
  · rw [addLink_instances_length]
    exact Nat.lt_succ_self _
  · intro n hn h
    exact Nat.ne_of_lt hn h

end AddLink

/-- **Structural maximality** (the paper's Fact 2.10, F32). An interaction admissible on `A` is
complete for `Completion.maximal` exactly when no interaction admissible on `A` strictly extends
it. -/
theorem complete_maximal_iff {P : ι → Clause Symbol} {A : Symbol → Prop} {δ : Interaction ι}
    (h : δ.Admissible P A) :
    δ.Complete P A .maximal ↔ ¬ ∃ δ' : Interaction ι, δ'.Admissible P A ∧ δ'.StrictlyExtends δ := by
  constructor
  · rintro hc ⟨δ', hδ', hext⟩
    obtain ⟨f, o, ho, hunl, o', hlink⟩ := hext.exists_link h hδ'
    obtain ⟨a, b, ha, hb, hA, hab⟩ := hδ'.linked hlink
    rw [f.literal_relabel P ho] at ha
    obtain ⟨j, hj, hjk⟩ := item_eq_some.mp (literal_eq_some.mp hb)
    exact hunl (hc o a ha ⟨hA, j, o'.pos, b, hjk, hab⟩)
  · intro hno o a ha hreq
    by_cases hunl : o ∈ δ.endpoints
    · exact hunl
    · obtain ⟨hA, i, k, b, hb, hab⟩ := hreq
      exact absurd ⟨δ.addLink i o k, addLink_admissible h ha hunl hb hA hab,
        addLink_strictlyExtends⟩ hno

end Interaction

end TranscendentalSyntax
