import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Interactions.Occurrences
import TranscendentalSyntax.Interactions.Slots
import TranscendentalSyntax.Interactions.Transfer

/-!
# Replacing the instances of an interaction

Lemma 2.9 (RES-010), "Replacing instances", of Paper IV (Resources) at main 2edd31c7, part (1),
its first sentence. Let `δ` be an interaction of the programme `P` that is accepted on the
symbols `A` under completeness, the core's `Interaction.Accepted P A .closed`, and `θ` a unifier
of its equations. Give each instance `n` of `δ`, with index `i`, an index `i' n` of the
programme `P'`, a bijection `s n` from the positions of `P i` onto those of `P' (i' n)`, and a
substitution `ρ n`, such that the item of `P' (i' n)` at `s n r`, under `ρ n`, is the item of
`P i` at `r`, renamed by the instance `n`, under `θ` (`Replaces`). The interaction
`δ.replace i' s` has an instance of `P' (i' n)` for each instance `n` of `δ`, and a link for each
link of `δ`, moved by `(n, r) ↦ (n, s n r)` (`moveOcc`). Then:

* `itemWith_replace`, the first display of the paper's proof: the substitution
  `replaceSubst ρ`, which acts on the variables of the instance `n` as `ρ n` acts on those of its
  clause, shows at each moved occurrence the item that `θ` shows at the occurrence of `δ`;
* `replace_solves`: so `replaceSubst ρ` unifies the equations of `δ.replace i' s`;
* `replace_accepted`: `δ.replace i' s` is accepted on `A` under completeness.

The proof is the paper's. A substitution keeps the sign and the symbol of a literal, so each
link of `δ.replace i' s` joins literals with the signs and the symbols of the link of `δ` it
comes from (`literal_replace`). Its links are disjoint, as the moves are injective on the
occurrences of `δ`; it is connected, as each link keeps its instances (`Reaches.lift`); and each
of its occurrences comes from one of `δ`, as the position maps are onto, so a literal on `A`
there is linked.

Uses, from the core: `Term` with `var`, `subst` and `rename`, `Term.subst_rename`; `Item` with
`literal`, `literal.injEq`, `term`, `subst` and `rename`, `Item.subst_comp`; `Literal` with `sign`,
`symbol`, `arg`, `subst` and `rename`; `Clause`; `Occurrence` with `mk`, `mk.injEq`, `inst` and
`pos`; `slot`, `unslot`, `unslot_slot`; `Interaction` with `instances`, `links`, `item`, `literal`,
`endpoints`, `occurrences`, `argument`, `equations`, `itemWith` and `Reaches`;
`Interaction.Admissible` with `nonempty`, `complementary`, `disjoint` and `connected`;
`Interaction.Accepted` with `admissible` and `complete`; `Completion`, `Completion.closed`,
`Completion.Requires`; `Interaction.item_eq_some`, `Interaction.literal_eq_some`,
`Interaction.mem_endpoints`, `Interaction.mem_occurrences`, `Interaction.mem_occurrences_iff`,
`Interaction.inst_lt_of_item_eq_some`, `Interaction.Admissible.exists_item`,
`Interaction.solves_equations_iff`, `Interaction.solves_of_links`, `Interaction.Reaches.refl`,
`Interaction.Reaches.tail`, `Interaction.Reaches.lift`; `FiniteUnification.Solves`.
-/

namespace TranscendentalSyntax
namespace Interaction

open FiniteUnification

universe u u' v
variable {ι : Type u} {ι' : Type u'} {Symbol : Type v}

/-- An occurrence moved by position maps: `(n, r) ↦ (n, s n r)`. -/
def moveOcc (s : Nat → Nat → Nat) (o : Occurrence) : Occurrence :=
  ⟨o.inst, s o.inst o.pos⟩

/-- The interaction of Lemma 2.9: an instance of `P' (i' n)` for each instance `n` of `δ`, and
the links of `δ` moved by the position maps `s`. -/
def replace (i' : Nat → ι') (s : Nat → Nat → Nat) (δ : Interaction ι) : Interaction ι' where
  instances := (List.range δ.instances.length).map i'
  links := δ.links.map fun l => (moveOcc s l.1, moveOcc s l.2)

/-- The substitution that acts on the variables of the instance `n` as `ρ n` acts on the
variables of its clause: it sends `slot n x` to `ρ n x`, and fixes every other variable. -/
def replaceSubst (ρ : Nat → Nat → Term Symbol) (v : Nat) : Term Symbol :=
  match unslot v with
  | some (n, x) => ρ n x
  | none => .var v

/-- The data of Lemma 2.9, for the interaction `δ` of `P` and the substitution `θ`: for each
instance `n` of `δ`, with index `i`, the position map `s n` is a bijection from the positions of
`P i` onto those of `P' (i' n)`, and the item of `P' (i' n)` at `s n r`, under `ρ n`, is the item
of `P i` at `r`, renamed by the instance `n`, under `θ`. -/
structure Replaces (P : ι → Clause Symbol) (P' : ι' → Clause Symbol) (δ : Interaction ι)
    (θ : Nat → Term Symbol) (i' : Nat → ι') (s : Nat → Nat → Nat)
    (ρ : Nat → Nat → Term Symbol) : Prop where
  item : ∀ n i r x, δ.instances[n]? = some i → (P i)[r]? = some x →
    ∃ x', (P' (i' n))[s n r]? = some x' ∧ x'.subst (ρ n) = (x.rename (slot n)).subst θ
  inj : ∀ n i r r', δ.instances[n]? = some i → r < (P i).length → r' < (P i).length →
    s n r = s n r' → r = r'
  surj : ∀ n i r', δ.instances[n]? = some i → r' < (P' (i' n)).length →
    ∃ r, r < (P i).length ∧ s n r = r'

variable {P : ι → Clause Symbol} {P' : ι' → Clause Symbol} {δ : Interaction ι}
  {θ : Nat → Term Symbol} {i' : Nat → ι'} {s : Nat → Nat → Nat} {ρ : Nat → Nat → Term Symbol}

/-- The instance `n` of `δ.replace i' s` has the index `i' n`, for every instance `n` of `δ`. -/
theorem getElem?_replace {n : Nat} (hn : n < δ.instances.length) :
    (δ.replace i' s).instances[n]? = some (i' n) := by
  simp [replace, hn]

/-- The moves are injective on the occurrences of `δ`, as the position maps are. -/
theorem moveOcc_inj (h : Replaces P P' δ θ i' s ρ) {o₁ o₂ : Occurrence}
    (h₁ : o₁ ∈ δ.occurrences P) (h₂ : o₂ ∈ δ.occurrences P)
    (he : moveOcc s o₁ = moveOcc s o₂) : o₁ = o₂ := by
  obtain ⟨n₁, r₁⟩ := o₁
  obtain ⟨n₂, r₂⟩ := o₂
  simp only [moveOcc, Occurrence.mk.injEq] at he
  obtain ⟨rfl, hr⟩ := he
  obtain ⟨i₁, hi₁, hr₁⟩ := mem_occurrences.1 h₁
  obtain ⟨i₂, hi₂, hr₂⟩ := mem_occurrences.1 h₂
  obtain rfl := Option.some.inj (hi₁.symm.trans hi₂)
  rw [h.inj n₁ i₁ r₁ r₂ hi₁ hr₁ hr₂ hr]

/-- The first display of the proof of Lemma 2.9: at the occurrence moved from an occurrence `o`
of `δ` that holds an item, `replaceSubst ρ` shows the item that `θ` shows at `o`. -/
theorem itemWith_replace (h : Replaces P P' δ θ i' s ρ) {o : Occurrence} {x : Item Symbol}
    (ho : δ.item P o = some x) :
    (δ.replace i' s).itemWith P' (replaceSubst ρ) (moveOcc s o) = δ.itemWith P θ o := by
  obtain ⟨i, hn, hr⟩ := item_eq_some.1 ho
  obtain ⟨x', hx', he⟩ := h.item o.inst i o.pos x hn hr
  have hi : (δ.replace i' s).item P' (moveOcc s o) = some x' :=
    item_eq_some.2 ⟨i' o.inst, getElem?_replace (n := o.inst) (inst_lt_of_item_eq_some ho), hx'⟩
  rw [itemWith, itemWith, hi, ho, Option.map_some, Option.map_some, ← he]
  simp only [moveOcc, Item.rename, Item.subst_comp, Term.subst_var, replaceSubst, unslot_slot]

/-- A link end of `δ` that holds the literal `a` moves to an occurrence that holds a literal with
the sign and the symbol of `a`. -/
theorem literal_replace (h : Replaces P P' δ θ i' s ρ) {o : Occurrence} {a : Literal Symbol}
    (ho : δ.literal P o = some a) :
    ∃ a', (δ.replace i' s).literal P' (moveOcc s o) = some a' ∧ a'.sign = a.sign ∧
      a'.symbol = a.symbol := by
  have hx := literal_eq_some.1 ho
  obtain ⟨i, hn, hr⟩ := item_eq_some.1 hx
  obtain ⟨x', hx', he⟩ := h.item o.inst i o.pos _ hn hr
  have hi : (δ.replace i' s).item P' (moveOcc s o) = some x' :=
    item_eq_some.2 ⟨i' o.inst, getElem?_replace (n := o.inst) (inst_lt_of_item_eq_some hx), hx'⟩
  cases x' with
  | term t => simp [Item.subst, Item.rename] at he
  | literal a' =>
    simp only [Item.subst, Item.rename, Item.literal.injEq] at he
    refine ⟨a', literal_eq_some.2 hi, ?_, ?_⟩
    · simpa [Literal.subst] using congrArg Literal.sign he
    · simpa [Literal.subst] using congrArg Literal.symbol he

/-- The ends of the links of `δ.replace i' s` are the moved ends of the links of `δ`. -/
theorem endpoints_replace : (δ.replace i' s).endpoints = δ.endpoints.map (moveOcc s) := by
  simp [endpoints, replace, List.flatMap_map, List.map_flatMap]

/-- The equations of `δ.replace i' s` have the unifier `replaceSubst ρ`: each of its links comes
from a link of `δ` whose ends show under `θ` what its ends show under `replaceSubst ρ`. -/
theorem replace_solves (h : Replaces P P' δ θ i' s ρ) {A : Symbol → Prop}
    (hδ : δ.Admissible P A) (hθ : Solves (δ.equations P) θ) :
    Solves ((δ.replace i' s).equations P') (replaceSubst ρ) := by
  refine solves_of_links hθ fun l' hl' => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
  obtain ⟨x₁, hx₁⟩ := hδ.exists_item (mem_endpoints.2 ⟨l, hl, .inl rfl⟩)
  obtain ⟨x₂, hx₂⟩ := hδ.exists_item (mem_endpoints.2 ⟨l, hl, .inr rfl⟩)
  exact ⟨l, hl, itemWith_replace h hx₁, itemWith_replace h hx₂⟩

/-- **Lemma 2.9(1) (RES-010)**, its first sentence: `δ.replace i' s` is an interaction of `P'`
accepted on `A` under completeness. -/
theorem replace_accepted (h : Replaces P P' δ θ i' s ρ) {A : Symbol → Prop}
    (hδ : δ.Accepted P A .closed) (hθ : Solves (δ.equations P) θ) :
    (δ.replace i' s).Accepted P' A .closed := by
  have hs := replace_solves h hδ.admissible hθ
  have hlen : (δ.replace i' s).instances.length = δ.instances.length := by simp [replace]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨_, hs⟩, ?_⟩
  · have := hδ.admissible.nonempty
    simp only [replace, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    intro h0
    exact this (List.eq_nil_of_length_eq_zero h0)
  · intro l' hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨a, b, ha, hb, hA, hc⟩ := hδ.admissible.complementary l hl
    obtain ⟨a', ha', hsa, hya⟩ := literal_replace h ha
    obtain ⟨b', hb', hsb, hyb⟩ := literal_replace h hb
    refine ⟨a', b', ha', hb', hya ▸ hA, hsa ▸ hsb ▸ hc.1, hya ▸ hyb ▸ hc.2.1, ?_⟩
    have hab := (solves_equations_iff.1 hs) _ hl' (a'.arg.rename (slot (moveOcc s l.1).inst))
      (b'.arg.rename (slot (moveOcc s l.2).inst)) (by simp [argument, ha'])
      (by simp [argument, hb'])
    rw [Term.subst_rename, Term.subst_rename] at hab
    exact ⟨_, _, hab⟩
  · rw [endpoints_replace]
    refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun h₁ h₂ hne he => hne ?_)
      hδ.admissible.disjoint)
    exact moveOcc_inj h (mem_occurrences_iff.2 (hδ.admissible.exists_item h₁))
      (mem_occurrences_iff.2 (hδ.admissible.exists_item h₂)) he
  · intro n hn
    rw [hlen] at hn
    refine Reaches.lift id (fun n m hadj => ?_) (hδ.admissible.connected n hn)
    obtain ⟨l, hl, hnm⟩ := hadj
    exact .tail (.refl _) ⟨_, List.mem_map_of_mem hl, by simpa [moveOcc] using hnm⟩
  · intro o' a' ho' hreq
    obtain ⟨n, r'⟩ := o'
    have hx' := literal_eq_some.1 ho'
    obtain ⟨j, hj, hr'⟩ := item_eq_some.1 hx'
    have hn : n < δ.instances.length := by
      have := inst_lt_of_item_eq_some hx'
      rwa [hlen] at this
    obtain ⟨i, hi⟩ : ∃ i, δ.instances[n]? = some i := ⟨_, List.getElem?_eq_getElem hn⟩
    rw [getElem?_replace hn] at hj
    obtain rfl := Option.some.inj hj
    obtain ⟨r, hr, rfl⟩ := h.surj n i r' hi (List.getElem?_eq_some_iff.1 hr').1
    obtain ⟨x, hx⟩ : ∃ x, (P i)[r]? = some x := ⟨_, List.getElem?_eq_getElem hr⟩
    obtain ⟨x', hx'', he⟩ := h.item n i r x hi hx
    rw [hr'] at hx''
    obtain rfl := Option.some.inj hx''
    cases x with
    | term t => simp [Item.subst, Item.rename] at he
    | literal a =>
      simp only [Item.subst, Item.rename, Item.literal.injEq] at he
      have hsym : a'.symbol = a.symbol := by simpa [Literal.subst] using congrArg Literal.symbol he
      have hm : (⟨n, r⟩ : Occurrence) ∈ δ.endpoints :=
        hδ.complete ⟨n, r⟩ a (literal_eq_some.2 (item_eq_some.2 ⟨i, hi, hx⟩))
          (by simpa [Completion.Requires, hsym] using hreq)
      rw [endpoints_replace]
      exact List.mem_map_of_mem hm

end Interaction
end TranscendentalSyntax
