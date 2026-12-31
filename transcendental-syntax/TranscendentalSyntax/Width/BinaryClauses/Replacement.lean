import TranscendentalSyntax.Execution.Replacement
import TranscendentalSyntax.Width.BinaryClauses.Interaction

/-!
# Replacing the flows of a path or a cycle

Lemma 2.9 (RES-010), "Replacing instances", of Paper IV (Resources) at main 2edd31c7, part (1),
its second sentence. Take the data of part (1) (`Interaction.Replaces`, in
`Execution/Replacement.lean`) for an interaction `δ` of a programme `P`. A substitution keeps the
sign and the symbol of a literal (`Item.literal_of_subst`), so:

* `positions_replace`: when the clauses of an instance of `δ` and of the new instance are flows
  written with their negative literal first, the position map fixes the negative position `0`
  and the positive position `1`;
* `links_replace` and `edge_replace`: so, when `δ` is admissible, its clauses are flows and the
  clauses of `δ.replace i' s` are flows written in that way, `δ.replace i' s` has the links and
  the edges of `δ`;
* `order_replace`: so `δ.replace i' s` is a path or a cycle exactly when `δ` is, with its
  instances in the same order: a numbering of the instances is an `Order` for one exactly when it
  is one for the other.

As in the paper, which asks it of the clauses of `Γ`, only the clauses of the instances need be
flows, not every clause of `P` or `P'`. The paper writes a flow with its negative literal first,
as `Flow.clause` does. The paths and cycles of the library (`Order`) read the links at those
positions, so `positions_replace` and the theorems after it take the new clauses in that form.

Uses, from the core: `Term`; `Item` with `literal` and `literal.injEq`, `Item.literal_of_subst`;
`Literal` with `sign`; `Sign.neg`, `Sign.pos`; `Clause`; `Occurrence` with `inst` and `pos`;
`Interaction` with `instances`, `links`, `occurrences` and `Linked`; `Interaction.Admissible`,
`Interaction.Admissible.exists_item`, `Interaction.mem_occurrences`,
`Interaction.mem_occurrences_iff`, `Interaction.mem_endpoints`; `ResourceInteraction.Flow` with
`input`, `output`, `left`, `right` and `clause`, `ResourceInteraction.Edge`,
`ResourceInteraction.Order`; from `Execution/Replacement.lean`, `Interaction.moveOcc`,
`Interaction.replace`, `Interaction.Replaces` with `item`, `Interaction.getElem?_replace`.
-/

namespace TranscendentalSyntax
namespace ResourceInteraction

universe u u' v
variable {ι : Type u} {ι' : Type u'} {Symbol : Type v}
variable {P : ι → Clause Symbol} {P' : ι' → Clause Symbol} {δ : Interaction ι}
  {θ : Nat → Term Symbol} {i' : Nat → ι'} {s : Nat → Nat → Nat} {ρ : Nat → Nat → Term Symbol}

/-- In a flow, the negative literal is at the position `0` and the positive one at `1`. -/
theorem Flow.literal_shape {f : Flow Symbol} {r : Nat} {a : Literal Symbol}
    (h : f.clause[r]? = some (.literal a)) :
    (r = 0 ∧ a.sign = .neg) ∨ (r = 1 ∧ a.sign = .pos) := by
  rcases r with _ | _ | r
  · simp only [Flow.clause, List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq] at h
    subst h
    exact .inl ⟨rfl, rfl⟩
  · simp only [Flow.clause, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Item.literal.injEq] at h
    subst h
    exact .inr ⟨rfl, rfl⟩
  · simp [Flow.clause] at h

/-- **Lemma 2.9(1) (RES-010)**: when the clauses of the instance `n` of `δ` and of the instance
`n` of `δ.replace i' s` are flows written with the negative literal first, the position map
`s n` fixes the negative position `0` and the positive position `1`, as a substitution keeps
signs. -/
theorem positions_replace (h : Interaction.Replaces P P' δ θ i' s ρ) {n : Nat} {i : ι}
    (hi : δ.instances[n]? = some i) {f f' : Flow Symbol} (hf : P i = f.clause)
    (hf' : P' (i' n) = f'.clause) : s n 0 = 0 ∧ s n 1 = 1 := by
  have hc₀ : (P i)[0]? = some (.literal ⟨.neg, f.input, f.left⟩) := by rw [hf]; rfl
  have hc₁ : (P i)[1]? = some (.literal ⟨.pos, f.output, f.right⟩) := by rw [hf]; rfl
  obtain ⟨x₀, hx₀, he₀⟩ := h.item n i 0 _ hi hc₀
  obtain ⟨x₁, hx₁, he₁⟩ := h.item n i 1 _ hi hc₁
  obtain ⟨a₀, rfl, hs₀, -⟩ := Item.literal_of_subst he₀
  obtain ⟨a₁, rfl, hs₁, -⟩ := Item.literal_of_subst he₁
  have hs₀' : a₀.sign = .neg := hs₀
  have hs₁' : a₁.sign = .pos := hs₁
  rw [hf'] at hx₀ hx₁
  constructor
  · rcases Flow.literal_shape hx₀ with ⟨e, -⟩ | ⟨-, e⟩
    · exact e
    · cases hs₀'.symm.trans e
  · rcases Flow.literal_shape hx₁ with ⟨-, e⟩ | ⟨e, -⟩
    · cases hs₁'.symm.trans e
    · exact e

/-- When the clauses of `δ` are flows, and those of `δ.replace i' s` are flows written with the
negative literal first, the moves fix the occurrences of `δ`. -/
theorem moveOcc_eq_self (h : Interaction.Replaces P P' δ θ i' s ρ)
    (hP : ∀ (n : Nat) (i : ι), δ.instances[n]? = some i → ∃ f : Flow Symbol, P i = f.clause)
    (hP' : ∀ (n : Nat) (j : ι'), (δ.replace i' s).instances[n]? = some j →
      ∃ f : Flow Symbol, P' j = f.clause)
    {o : Occurrence} (ho : o ∈ δ.occurrences P) : Interaction.moveOcc s o = o := by
  obtain ⟨i, hi, hr⟩ := Interaction.mem_occurrences.1 ho
  obtain ⟨f, hf⟩ := hP _ _ hi
  obtain ⟨f', hf'⟩ :=
    hP' _ _ (Interaction.getElem?_replace (i' := i') (s := s) (List.getElem?_eq_some_iff.1 hi).1)
  obtain ⟨h0, h1⟩ := positions_replace h hi hf hf'
  have hr2 : o.pos < 2 := by simpa [hf, Flow.clause] using hr
  have hpos : s o.inst o.pos = o.pos := by
    rcases (by omega : o.pos = 0 ∨ o.pos = 1) with e | e <;> rw [e]
    · exact h0
    · exact h1
  show (⟨o.inst, s o.inst o.pos⟩ : Occurrence) = o
  rw [hpos]

/-- **Lemma 2.9(1) (RES-010)**: when `δ` is admissible, its clauses are flows, and the clauses of
`δ.replace i' s` are flows written with the negative literal first, `δ.replace i' s` has the
links of `δ`. -/
theorem links_replace (h : Interaction.Replaces P P' δ θ i' s ρ)
    (hP : ∀ (n : Nat) (i : ι), δ.instances[n]? = some i → ∃ f : Flow Symbol, P i = f.clause)
    (hP' : ∀ (n : Nat) (j : ι'), (δ.replace i' s).instances[n]? = some j →
      ∃ f : Flow Symbol, P' j = f.clause)
    {A : Symbol → Prop} (hδ : δ.Admissible P A) : (δ.replace i' s).links = δ.links := by
  show δ.links.map (fun l => (Interaction.moveOcc s l.1, Interaction.moveOcc s l.2)) = δ.links
  refine (List.map_congr_left fun l hl => ?_).trans (List.map_id' δ.links)
  show (Interaction.moveOcc s l.1, Interaction.moveOcc s l.2) = l
  rw [moveOcc_eq_self h hP hP' (Interaction.mem_occurrences_iff.2
      (hδ.exists_item (Interaction.mem_endpoints.2 ⟨l, hl, .inl rfl⟩))),
    moveOcc_eq_self h hP hP' (Interaction.mem_occurrences_iff.2
      (hδ.exists_item (Interaction.mem_endpoints.2 ⟨l, hl, .inr rfl⟩)))]

/-- **Lemma 2.9(1) (RES-010)**, edge by edge: under the hypotheses of `links_replace`,
`δ.replace i' s` has the edges of `δ`, the closing edge of a cycle included, so a path stays a
path and a cycle stays a cycle. -/
theorem edge_replace (h : Interaction.Replaces P P' δ θ i' s ρ)
    (hP : ∀ (n : Nat) (i : ι), δ.instances[n]? = some i → ∃ f : Flow Symbol, P i = f.clause)
    (hP' : ∀ (n : Nat) (j : ι'), (δ.replace i' s).instances[n]? = some j →
      ∃ f : Flow Symbol, P' j = f.clause)
    {A : Symbol → Prop} (hδ : δ.Admissible P A) (a b : Nat) :
    Edge (δ.replace i' s) a b ↔ Edge δ a b := by
  simp only [Edge, Interaction.Linked, links_replace h hP hP' hδ]

/-- **Lemma 2.9(1) (RES-010)**: under the hypotheses of `links_replace`, `δ.replace i' s` is a
path or a cycle exactly when `δ` is, with its instances in the same order. -/
theorem order_replace (h : Interaction.Replaces P P' δ θ i' s ρ)
    (hP : ∀ (n : Nat) (i : ι), δ.instances[n]? = some i → ∃ f : Flow Symbol, P i = f.clause)
    (hP' : ∀ (n : Nat) (j : ι'), (δ.replace i' s).instances[n]? = some j →
      ∃ f : Flow Symbol, P' j = f.clause)
    {A : Symbol → Prop} (hδ : δ.Admissible P A) (d : Nat) (x : Nat → Nat) :
    Order (δ.replace i' s) d x ↔ Order δ d x := by
  have hE : Edge (δ.replace i' s) = Edge δ :=
    funext fun a => funext fun b => propext (edge_replace h hP hP' hδ a b)
  have hlen : (δ.replace i' s).instances.length = δ.instances.length := by
    simp [Interaction.replace]
  unfold Order
  rw [hE, hlen]

end ResourceInteraction
end TranscendentalSyntax
