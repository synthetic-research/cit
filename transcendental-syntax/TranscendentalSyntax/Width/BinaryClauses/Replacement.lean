import TranscendentalSyntax.Execution.Replacement
import TranscendentalSyntax.Width.BinaryClauses.Interaction

/-!
# Replacing the flows of a path or a cycle

Lemma 2.9 (RES-010), "Replacing instances", of Paper IV (Resources) at main 2edd31c7, part (1),
its second sentence. Take the data of part (1) (`Interaction.Replaces`, in
`Execution/Replacement.lean`) for an interaction `δ` of a programme of flows, `programme F`. A
substitution keeps the sign and the symbol of a literal, so:

* `flow_replace`: for any programme `P'`, the clause of each new instance is a flow, up to the
  order of its two literals;
* `positions_replace`: when `P'` is a programme of flows `programme F'`, each position map fixes
  the negative position `0` and the positive position `1`;
* `links_replace` and `edge_replace`: so, when `δ` is admissible, `δ.replace i' s` has the links
  and the edges of `δ`;
* `order_replace`: so `δ.replace i' s` is a path or a cycle exactly when `δ` is, with its
  instances in the same order: a numbering of the instances is an `Order` for one exactly when it
  is one for the other.

The paper writes a flow with its negative literal first, as `programme F` does. The paths and
cycles of the library (`Order`) read the links at those positions, so `order_replace` takes `P'`
of that form.

Uses, from the core: `Term`; `Item` with `literal`, `literal.injEq`, `term` and `subst`; `Literal`
with `sign`, `symbol` and `arg`, `Literal.subst`, `Literal.subst_sign`, `Literal.subst_symbol`;
`Sign.neg`, `Sign.pos`; `Clause`; `Occurrence` with `inst` and `pos`; `Interaction` with
`instances`, `links`, `literal`, `occurrences` and `Linked`; `Interaction.Admissible`,
`Interaction.Admissible.exists_item`, `Interaction.item_eq_some`, `Interaction.literal_eq_some`,
`Interaction.mem_occurrences`, `Interaction.mem_occurrences_iff`, `Interaction.mem_endpoints`;
`ResourceInteraction.Flow` with `mk` and `clause`, `ResourceInteraction.neg`,
`ResourceInteraction.pos`, `ResourceInteraction.programme`, `ResourceInteraction.Edge`,
`ResourceInteraction.Order`, `ResourceInteraction.literal_shape`; from `Execution/Replacement.lean`,
`Interaction.moveOcc`, `Interaction.replace`, `Interaction.Replaces` with `item`, `inj` and `surj`,
`Interaction.getElem?_replace`.
-/

namespace TranscendentalSyntax
namespace ResourceInteraction

universe u u' v
variable {ι : Type u} {ι' : Type u'} {Symbol : Type v}
variable {F : ι → Flow Symbol} {δ : Interaction ι} {θ : Nat → Term Symbol} {i' : Nat → ι'}
  {s : Nat → Nat → Nat} {ρ : Nat → Nat → Term Symbol}

/-- An item that a substitution sends to a literal is a literal, with the sign and the symbol of
that literal. -/
theorem literal_of_subst {x : Item Symbol} {σ : Nat → Term Symbol} {a : Literal Symbol}
    (h : x.subst σ = .literal a) :
    ∃ b : Literal Symbol, x = .literal b ∧ b.sign = a.sign ∧ b.symbol = a.symbol := by
  cases x with
  | term t => simp [Item.subst] at h
  | literal b =>
    simp only [Item.subst, Item.literal.injEq] at h
    exact ⟨b, rfl, by rw [← h, Literal.subst_sign], by rw [← h, Literal.subst_symbol]⟩

/-- **Lemma 2.9(1) (RES-010)**: the clause of each new instance is a flow, up to the order of its
two literals, for any programme `P'`. -/
theorem flow_replace {P' : ι' → Clause Symbol}
    (h : Interaction.Replaces (programme F) P' δ θ i' s ρ) {n : Nat}
    (hn : n < δ.instances.length) : ∃ f : Flow Symbol, (P' (i' n)).Perm f.clause := by
  have hi : δ.instances[n]? = some δ.instances[n] := List.getElem?_eq_some_iff.2 ⟨hn, rfl⟩
  obtain ⟨x₀, hx₀, he₀⟩ := h.item n _ 0 _ hi rfl
  obtain ⟨x₁, hx₁, he₁⟩ := h.item n _ 1 _ hi rfl
  obtain ⟨a₀, rfl, hs₀, -⟩ := literal_of_subst he₀
  obtain ⟨a₁, rfl, hs₁, -⟩ := literal_of_subst he₁
  have hs₀' : a₀.sign = .neg := hs₀
  have hs₁' : a₁.sign = .pos := hs₁
  have hne : s n 0 ≠ s n 1 := fun he =>
    absurd (h.inj n _ 0 1 hi (by simp [programme, Flow.clause])
      (by simp [programme, Flow.clause]) he) (by decide)
  have h₀ := (List.getElem?_eq_some_iff.1 hx₀).1
  have h₁ := (List.getElem?_eq_some_iff.1 hx₁).1
  have hs : ∀ r', r' < (P' (i' n)).length → r' = s n 0 ∨ r' = s n 1 := fun r' hr' => by
    obtain ⟨r, hr, rfl⟩ := h.surj n _ r' hi hr'
    have hr2 : r < 2 := by simpa [programme, Flow.clause] using hr
    rcases r with _ | _ | r
    · exact .inl rfl
    · exact .inr rfl
    · omega
  have hlen : (P' (i' n)).length = 2 := by
    have hle : (P' (i' n)).length ≤ 2 := Nat.le_of_not_lt fun h3 => by
      rcases hs 0 (by omega) with e0 | e0 <;> rcases hs 1 (by omega) with e1 | e1 <;>
        rcases hs 2 h3 with e2 | e2 <;> omega
    omega
  obtain ⟨y₀, y₁, hL⟩ : ∃ y₀ y₁, P' (i' n) = [y₀, y₁] := by
    rcases hc : P' (i' n) with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, l⟩⟩⟩
    · simp only [hc, List.length_nil] at hlen
      omega
    · simp only [hc, List.length_cons, List.length_nil] at hlen
      omega
    · exact ⟨y₀, y₁, rfl⟩
    · simp only [hc, List.length_cons] at hlen
      omega
  rw [hL] at hx₀ hx₁ ⊢
  have hf : ∀ b : Literal Symbol, b.sign = .neg → ∀ c : Literal Symbol, c.sign = .pos →
      [Item.literal b, Item.literal c] = (Flow.mk b.symbol c.symbol b.arg c.arg).clause := by
    rintro ⟨_, _, _⟩ hb ⟨_, _, _⟩ hc
    cases hb
    cases hc
    rfl
  refine ⟨⟨a₀.symbol, a₁.symbol, a₀.arg, a₁.arg⟩, ?_⟩
  rw [← hf a₀ hs₀' a₁ hs₁']
  have hab : (s n 0 = 0 ∧ s n 1 = 1) ∨ (s n 0 = 1 ∧ s n 1 = 0) := by omega
  rcases hab with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
  · rw [e₀] at hx₀
    rw [e₁] at hx₁
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx₀ hx₁
    subst hx₀ hx₁
    exact List.Perm.refl _
  · rw [e₀] at hx₀
    rw [e₁] at hx₁
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx₀ hx₁
    subst hx₀ hx₁
    exact List.Perm.swap _ _ []

/-- **Lemma 2.9(1) (RES-010)**: between programmes of flows, each position map fixes the negative
position `0` and the positive position `1`, as a substitution keeps signs. -/
theorem positions_replace {F' : ι' → Flow Symbol}
    (h : Interaction.Replaces (programme F) (programme F') δ θ i' s ρ) {n : Nat}
    (hn : n < δ.instances.length) : s n 0 = 0 ∧ s n 1 = 1 := by
  have hi : δ.instances[n]? = some δ.instances[n] := List.getElem?_eq_some_iff.2 ⟨hn, rfl⟩
  obtain ⟨x₀, hx₀, he₀⟩ := h.item n _ 0 _ hi rfl
  obtain ⟨x₁, hx₁, he₁⟩ := h.item n _ 1 _ hi rfl
  obtain ⟨a₀, rfl, hs₀, -⟩ := literal_of_subst he₀
  obtain ⟨a₁, rfl, hs₁, -⟩ := literal_of_subst he₁
  have hs₀' : a₀.sign = .neg := hs₀
  have hs₁' : a₁.sign = .pos := hs₁
  have hl₀ : (δ.replace i' s).literal (programme F') ⟨n, s n 0⟩ = some a₀ :=
    Interaction.literal_eq_some.2
      (Interaction.item_eq_some.2 ⟨_, Interaction.getElem?_replace hn, hx₀⟩)
  have hl₁ : (δ.replace i' s).literal (programme F') ⟨n, s n 1⟩ = some a₁ :=
    Interaction.literal_eq_some.2
      (Interaction.item_eq_some.2 ⟨_, Interaction.getElem?_replace hn, hx₁⟩)
  constructor
  · rcases literal_shape hl₀ with ⟨e, -⟩ | ⟨-, e⟩
    · exact e
    · cases hs₀'.symm.trans e
  · rcases literal_shape hl₁ with ⟨-, e⟩ | ⟨e, -⟩
    · cases hs₁'.symm.trans e
    · exact e

/-- Between programmes of flows, the moves fix the occurrences of `δ`. -/
theorem moveOcc_eq_self {F' : ι' → Flow Symbol}
    (h : Interaction.Replaces (programme F) (programme F') δ θ i' s ρ) {o : Occurrence}
    (ho : o ∈ δ.occurrences (programme F)) : Interaction.moveOcc s o = o := by
  obtain ⟨i, hi, hr⟩ := Interaction.mem_occurrences.1 ho
  obtain ⟨h0, h1⟩ := positions_replace h (List.getElem?_eq_some_iff.1 hi).1
  have hr2 : o.pos < 2 := by simpa [programme, Flow.clause] using hr
  have hpos : s o.inst o.pos = o.pos := by
    rcases (by omega : o.pos = 0 ∨ o.pos = 1) with e | e <;> rw [e]
    · exact h0
    · exact h1
  show (⟨o.inst, s o.inst o.pos⟩ : Occurrence) = o
  rw [hpos]

/-- **Lemma 2.9(1) (RES-010)**: between programmes of flows, `δ.replace i' s` has the links of
`δ`. -/
theorem links_replace {F' : ι' → Flow Symbol}
    (h : Interaction.Replaces (programme F) (programme F') δ θ i' s ρ) {A : Symbol → Prop}
    (hδ : δ.Admissible (programme F) A) : (δ.replace i' s).links = δ.links := by
  show δ.links.map (fun l => (Interaction.moveOcc s l.1, Interaction.moveOcc s l.2)) = δ.links
  refine (List.map_congr_left fun l hl => ?_).trans (List.map_id' δ.links)
  show (Interaction.moveOcc s l.1, Interaction.moveOcc s l.2) = l
  rw [moveOcc_eq_self h (Interaction.mem_occurrences_iff.2
      (hδ.exists_item (Interaction.mem_endpoints.2 ⟨l, hl, .inl rfl⟩))),
    moveOcc_eq_self h (Interaction.mem_occurrences_iff.2
      (hδ.exists_item (Interaction.mem_endpoints.2 ⟨l, hl, .inr rfl⟩)))]

/-- Between programmes of flows, `δ.replace i' s` has the edges of `δ`. -/
theorem edge_replace {F' : ι' → Flow Symbol}
    (h : Interaction.Replaces (programme F) (programme F') δ θ i' s ρ) {A : Symbol → Prop}
    (hδ : δ.Admissible (programme F) A) (a b : Nat) :
    Edge (δ.replace i' s) a b ↔ Edge δ a b := by
  simp only [Edge, Interaction.Linked, links_replace h hδ]

/-- **Lemma 2.9(1) (RES-010)**: between programmes of flows, `δ.replace i' s` is a path or a cycle
exactly when `δ` is, with its instances in the same order. -/
theorem order_replace {F' : ι' → Flow Symbol}
    (h : Interaction.Replaces (programme F) (programme F') δ θ i' s ρ) {A : Symbol → Prop}
    (hδ : δ.Admissible (programme F) A) (d : Nat) (x : Nat → Nat) :
    Order (δ.replace i' s) d x ↔ Order δ d x := by
  have hE : Edge (δ.replace i' s) = Edge δ :=
    funext fun a => funext fun b => propext (edge_replace h hδ a b)
  have hlen : (δ.replace i' s).instances.length = δ.instances.length := by
    simp [Interaction.replace]
  unfold Order
  rw [hE, hlen]

end ResourceInteraction
end TranscendentalSyntax
