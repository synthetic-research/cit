import TranscendentalSyntax.Width.BinaryClauses.Replacement

/-!
# Paths and cycles by the signs of the literals

Lemma 2.9 (RES-010), "Replacing instances", of Paper IV (Resources), part (1), its second
sentence, for clauses written in either order. The paper reads the links of a path or a cycle by
the signs of the literals: they go from the positive literal of an instance to the negative
literal of the next (Proposition 2.8 (RES-009), "Paths and cycles"). The library's `Edge` and
`Order` read the links at the positions `1` and `0`, where `Flow.clause` writes the positive and
the negative literal, so `order_replace` takes the clauses in that form. Here:

* `SignedEdge P δ a b`: a link of `δ` joins a positive literal of the instance `a` to a negative
  literal of the instance `b`;
* `SignedOrder P δ d x`: `Order` with `SignedEdge` for `Edge`, so that the numbering `x` of the
  instances makes `δ` a path or a cycle, read by signs;
* `signedEdge_iff_edge` and `signedOrder_iff_order`: on flows written with the negative literal
  first, these are `Edge` and `Order`;
* `signedEdge_replace` and `signedOrder_replace`: for any programmes `P` and `P'` and an
  admissible `δ`, `δ.replace i' s` has the signed edges of `δ`, the closing edge of a cycle
  included, and it is a path or a cycle exactly when `δ` is, with its instances in the same order;
* `flow_replace_literals` and `flow_replace_perm`: when the clause of an instance of `δ` is a
  flow, written in either order, so is the clause of the new instance.

Two lemmas serve the proofs: `literal_sign_of_flows` and `literal_of_linked`.

Uses, from the core: `Term`; `Item` with `literal` and `Item.literal_of_subst`; `Literal` with
`sign`, `symbol` and `arg`; `Sign.neg`, `Sign.pos`; `Clause`; `Occurrence` with `inst` and `pos`;
`Interaction` with `instances`, `links`, `literal` and `Linked`; `Interaction.Admissible` with
`complementary`; `Interaction.item_eq_some`, `Interaction.literal_eq_some`;
`DirectedChain.Simple`, `DirectedChain.Inside`; `ResourceInteraction.Flow` with `mk`, `input`,
`output`, `left`, `right` and `clause`, `ResourceInteraction.pos`, `ResourceInteraction.neg`,
`ResourceInteraction.Edge`, `ResourceInteraction.Order`; from `Execution/Replacement.lean`,
`Interaction.moveOcc`, `Interaction.replace`, `Interaction.Replaces` with `item`, `inj` and
`surj`, `Interaction.literal_replace`; from `Width/BinaryClauses/Replacement.lean`,
`ResourceInteraction.Flow.literal_shape`.
-/

namespace TranscendentalSyntax
namespace ResourceInteraction

universe u u' v

variable {ι : Type u} {ι' : Type u'} {Symbol : Type v}
variable {P : ι → Clause Symbol} {P' : ι' → Clause Symbol} {δ : Interaction ι}
  {θ : Nat → Term Symbol} {i' : Nat → ι'} {s : Nat → Nat → Nat} {ρ : Nat → Nat → Term Symbol}

/-- **A signed edge** from the instance `a` to the instance `b` of `δ`: a link of `δ` joins an
occurrence of `a` that holds a positive literal to an occurrence of `b` that holds a negative
literal. The paper reads the links of a path in this way (Proposition 2.8 (RES-009)). -/
def SignedEdge (P : ι → Clause Symbol) (δ : Interaction ι) (a b : Nat) : Prop :=
  ∃ o o' : Occurrence, δ.Linked o o' ∧ o.inst = a ∧ o'.inst = b ∧
    (∃ c : Literal Symbol, δ.literal P o = some c ∧ c.sign = .pos) ∧
    (∃ c : Literal Symbol, δ.literal P o' = some c ∧ c.sign = .neg)

/-- **A path or a cycle, read by signs**: `Order` with `SignedEdge` for `Edge`. The numbering `x`
of `0, …, d` takes each instance once, consecutive instances are joined by signed edges, and any
other signed edge between them is the closing edge from `x d` to `x 0`. -/
def SignedOrder (P : ι → Clause Symbol) (δ : Interaction ι) (d : Nat) (x : Nat → Nat) : Prop :=
  DirectedChain.Simple (SignedEdge P δ) δ.instances.length d x ∧
  (∀ v < δ.instances.length, DirectedChain.Inside d x v) ∧
  (∀ i ≤ d, ∀ j ≤ d, SignedEdge P δ (x i) (x j) →
    (i < d ∧ j = i+1) ∨ (i = d ∧ j = 0))

/-- On flows written with the negative literal first, a literal of an instance is negative at the
position `0` and positive at the position `1`. -/
theorem literal_sign_of_flows
    (hP : ∀ (n : Nat) (i : ι), δ.instances[n]? = some i → ∃ f : Flow Symbol, P i = f.clause)
    {o : Occurrence} {c : Literal Symbol} (hc : δ.literal P o = some c) :
    (o.pos = 0 ∧ c.sign = .neg) ∨ (o.pos = 1 ∧ c.sign = .pos) := by
  obtain ⟨i, hi, hr⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hc)
  obtain ⟨f, hf⟩ := hP _ i hi
  rw [hf] at hr
  exact Flow.literal_shape hr

/-- The two ends of a link of an admissible interaction hold literals. -/
theorem literal_of_linked {A : Symbol → Prop} (hδ : δ.Admissible P A) {o o' : Occurrence}
    (hl : δ.Linked o o') : (∃ c, δ.literal P o = some c) ∧ ∃ c, δ.literal P o' = some c := by
  rcases hl with hm | hm
  · obtain ⟨a, b, ha, hb, -⟩ := hδ.complementary _ hm
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  · obtain ⟨a, b, ha, hb, -⟩ := hδ.complementary _ hm
    exact ⟨⟨b, hb⟩, ⟨a, ha⟩⟩

/-- On the flows of an admissible interaction, written with the negative literal first, a signed
edge is an `Edge`. -/
theorem signedEdge_iff_edge
    (hP : ∀ (n : Nat) (i : ι), δ.instances[n]? = some i → ∃ f : Flow Symbol, P i = f.clause)
    {A : Symbol → Prop} (hδ : δ.Admissible P A) (a b : Nat) :
    SignedEdge P δ a b ↔ Edge δ a b := by
  constructor
  · rintro ⟨⟨n, r⟩, ⟨n', r'⟩, hl, rfl, rfl, ⟨c, hc, hcs⟩, ⟨c', hc', hcs'⟩⟩
    have hr : r = 1 := by
      rcases literal_sign_of_flows hP hc with ⟨-, hs⟩ | ⟨hr, -⟩
      · exact absurd (hs.symm.trans hcs) (by decide)
      · exact hr
    have hr' : r' = 0 := by
      rcases literal_sign_of_flows hP hc' with ⟨hr', -⟩ | ⟨-, hs'⟩
      · exact hr'
      · exact absurd (hs'.symm.trans hcs') (by decide)
    subst hr hr'
    exact hl
  · intro he
    have hl : δ.Linked (pos a) (neg b) := he
    obtain ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩ := literal_of_linked hδ hl
    refine ⟨pos a, neg b, hl, rfl, rfl, ⟨c, hc, ?_⟩, ⟨c', hc', ?_⟩⟩
    · rcases literal_sign_of_flows hP hc with ⟨h0, -⟩ | ⟨-, hs⟩
      · exact absurd h0 (Nat.succ_ne_zero 0)
      · exact hs
    · rcases literal_sign_of_flows hP hc' with ⟨-, hs⟩ | ⟨h1, -⟩
      · exact hs
      · exact absurd h1 (Nat.succ_ne_zero 0).symm

/-- On the flows of an admissible interaction, written with the negative literal first, a path or
a cycle read by signs is an `Order`. -/
theorem signedOrder_iff_order
    (hP : ∀ (n : Nat) (i : ι), δ.instances[n]? = some i → ∃ f : Flow Symbol, P i = f.clause)
    {A : Symbol → Prop} (hδ : δ.Admissible P A) (d : Nat) (x : Nat → Nat) :
    SignedOrder P δ d x ↔ Order δ d x := by
  have hE : SignedEdge P δ = Edge δ :=
    funext fun a => funext fun b => propext (signedEdge_iff_edge hP hδ a b)
  unfold SignedOrder Order
  rw [hE]

/-- **Lemma 2.9(1) (RES-010)**, edge by edge, for clauses written in either order: for any
programmes `P` and `P'` and an admissible `δ`, `δ.replace i' s` has the signed edges of `δ`, the
closing edge of a cycle included. A link moves with its ends, and a substitution keeps the sign
of a literal. -/
theorem signedEdge_replace (h : Interaction.Replaces P P' δ θ i' s ρ) {A : Symbol → Prop}
    (hδ : δ.Admissible P A) (a b : Nat) :
    SignedEdge P' (δ.replace i' s) a b ↔ SignedEdge P δ a b := by
  constructor
  · rintro ⟨o, o', hl, rfl, rfl, ⟨c, hc, hcs⟩, ⟨c', hc', hcs'⟩⟩
    have key : ∀ o₁ o₂ : Occurrence, δ.Linked o₁ o₂ → Interaction.moveOcc s o₁ = o →
        Interaction.moveOcc s o₂ = o' → SignedEdge P δ o.inst o'.inst := by
      intro o₁ o₂ hm h₁ h₂
      obtain ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ := literal_of_linked hδ hm
      obtain ⟨a₁', ha₁', hsa, -⟩ := Interaction.literal_replace h ha₁
      obtain ⟨b₁', hb₁', hsb, -⟩ := Interaction.literal_replace h hb₁
      rw [h₁] at ha₁'
      rw [h₂] at hb₁'
      have e₁ : c = a₁' := Option.some.inj (hc.symm.trans ha₁')
      have e₂ : c' = b₁' := Option.some.inj (hc'.symm.trans hb₁')
      refine ⟨o₁, o₂, hm, ?_, ?_, ⟨a₁, ha₁, ?_⟩, ⟨b₁, hb₁, ?_⟩⟩
      · have e := congrArg Occurrence.inst h₁
        exact e
      · have e := congrArg Occurrence.inst h₂
        exact e
      · rw [← hsa, ← e₁, hcs]
      · rw [← hsb, ← e₂, hcs']
    rcases hl with hm | hm
    · have hm' : (o, o') ∈ δ.links.map fun l =>
          (Interaction.moveOcc s l.1, Interaction.moveOcc s l.2) := hm
      obtain ⟨⟨o₁, o₂⟩, hm₁, he⟩ := List.mem_map.1 hm'
      simp only [Prod.mk.injEq] at he
      exact key o₁ o₂ (Or.inl hm₁) he.1 he.2
    · have hm' : (o', o) ∈ δ.links.map fun l =>
          (Interaction.moveOcc s l.1, Interaction.moveOcc s l.2) := hm
      obtain ⟨⟨o₁, o₂⟩, hm₁, he⟩ := List.mem_map.1 hm'
      simp only [Prod.mk.injEq] at he
      exact key o₂ o₁ (Or.inr hm₁) he.2 he.1
  · rintro ⟨o, o', hl, rfl, rfl, ⟨c, hc, hcs⟩, ⟨c', hc', hcs'⟩⟩
    obtain ⟨c₁, hc₁, hs₁, -⟩ := Interaction.literal_replace h hc
    obtain ⟨c₂, hc₂, hs₂, -⟩ := Interaction.literal_replace h hc'
    refine ⟨Interaction.moveOcc s o, Interaction.moveOcc s o', ?_, rfl, rfl,
      ⟨c₁, hc₁, hs₁.trans hcs⟩, ⟨c₂, hc₂, hs₂.trans hcs'⟩⟩
    rcases hl with hm | hm
    · refine Or.inl ?_
      show (Interaction.moveOcc s o, Interaction.moveOcc s o') ∈
        δ.links.map fun l => (Interaction.moveOcc s l.1, Interaction.moveOcc s l.2)
      exact List.mem_map.2 ⟨(o, o'), hm, rfl⟩
    · refine Or.inr ?_
      show (Interaction.moveOcc s o', Interaction.moveOcc s o) ∈
        δ.links.map fun l => (Interaction.moveOcc s l.1, Interaction.moveOcc s l.2)
      exact List.mem_map.2 ⟨(o', o), hm, rfl⟩

/-- **Lemma 2.9(1) (RES-010)**, for clauses written in either order: for any programmes `P` and
`P'` and an admissible `δ`, `δ.replace i' s` is a path or a cycle, read by signs, exactly when
`δ` is, with its instances in the same order. -/
theorem signedOrder_replace (h : Interaction.Replaces P P' δ θ i' s ρ) {A : Symbol → Prop}
    (hδ : δ.Admissible P A) (d : Nat) (x : Nat → Nat) :
    SignedOrder P' (δ.replace i' s) d x ↔ SignedOrder P δ d x := by
  have hE : SignedEdge P' (δ.replace i' s) = SignedEdge P δ :=
    funext fun a => funext fun b => propext (signedEdge_replace h hδ a b)
  have hlen : (δ.replace i' s).instances.length = δ.instances.length := by
    simp [Interaction.replace]
  unfold SignedOrder
  rw [hE, hlen]

/-- When the clause of the instance `n` of `δ` holds two literals of opposite signs, in either
order, the clause of the new instance `n` is a flow, up to the order of its two literals. -/
theorem flow_replace_literals (h : Interaction.Replaces P P' δ θ i' s ρ) {n : Nat} {i : ι}
    (hi : δ.instances[n]? = some i) {b₀ b₁ : Literal Symbol}
    (hc : P i = [.literal b₀, .literal b₁]) (hs : b₀.sign ≠ b₁.sign) :
    ∃ f' : Flow Symbol, (P' (i' n)).Perm f'.clause := by
  have hc₀ : (P i)[0]? = some (.literal b₀) := by simp [hc]
  have hc₁ : (P i)[1]? = some (.literal b₁) := by simp [hc]
  have hlen₂ : (P i).length = 2 := by simp [hc]
  obtain ⟨x₀, hx₀, he₀⟩ := h.item n i 0 _ hi hc₀
  obtain ⟨x₁, hx₁, he₁⟩ := h.item n i 1 _ hi hc₁
  obtain ⟨a₀, rfl, hs₀, -⟩ := Item.literal_of_subst he₀
  obtain ⟨a₁, rfl, hs₁, -⟩ := Item.literal_of_subst he₁
  have hs₀' : a₀.sign = b₀.sign := hs₀
  have hs₁' : a₁.sign = b₁.sign := hs₁
  have hsa : a₀.sign ≠ a₁.sign := fun he => hs ((hs₀'.symm.trans he).trans hs₁')
  have hne : s n 0 ≠ s n 1 := fun he =>
    absurd (h.inj n i 0 1 hi (by omega) (by omega) he) (by decide)
  have h₀ := (List.getElem?_eq_some_iff.1 hx₀).1
  have h₁ := (List.getElem?_eq_some_iff.1 hx₁).1
  have hs' : ∀ r', r' < (P' (i' n)).length → r' = s n 0 ∨ r' = s n 1 := fun r' hr' => by
    obtain ⟨r, hr, rfl⟩ := h.surj n i r' hi hr'
    rcases r with _ | _ | r
    · exact .inl rfl
    · exact .inr rfl
    · omega
  have hlen : (P' (i' n)).length = 2 := by
    have hle : (P' (i' n)).length ≤ 2 := Nat.le_of_not_lt fun h3 => by
      rcases hs' 0 (by omega) with e0 | e0 <;> rcases hs' 1 (by omega) with e1 | e1 <;>
        rcases hs' 2 h3 with e2 | e2 <;> omega
    omega
  obtain ⟨y₀, y₁, hL⟩ : ∃ y₀ y₁, P' (i' n) = [y₀, y₁] := by
    rcases hc' : P' (i' n) with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, l⟩⟩⟩
    · simp only [hc', List.length_nil] at hlen
      omega
    · simp only [hc', List.length_cons, List.length_nil] at hlen
      omega
    · exact ⟨y₀, y₁, rfl⟩
    · simp only [hc', List.length_cons] at hlen
      omega
  rw [hL] at hx₀ hx₁ ⊢
  have hperm : List.Perm [y₀, y₁] [Item.literal a₀, Item.literal a₁] := by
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
  have hf : ∀ b : Literal Symbol, b.sign = .neg → ∀ c : Literal Symbol, c.sign = .pos →
      [Item.literal b, Item.literal c] = (Flow.mk b.symbol c.symbol b.arg c.arg).clause := by
    rintro ⟨_, _, _⟩ hb ⟨_, _, _⟩ hc
    cases hb
    cases hc
    rfl
  rcases e₀ : a₀.sign with _ | _ <;> rcases e₁ : a₁.sign with _ | _
  · exact absurd (e₀.trans e₁.symm) hsa
  · have hp := hperm.trans (List.Perm.swap (Item.literal a₁) (Item.literal a₀) [])
    rw [hf a₁ e₁ a₀ e₀] at hp
    exact ⟨_, hp⟩
  · rw [hf a₀ e₀ a₁ e₁] at hperm
    exact ⟨_, hperm⟩
  · exact absurd (e₀.trans e₁.symm) hsa

/-- **Lemma 2.9(1) (RES-010)**, for clauses written in either order: if the clause of the
`n`-th instance of `δ` is a flow, up to the order of its two literals, then so is the clause of
the `n`-th instance of `δ.replace i' s`, for any programme `P'`. -/
theorem flow_replace_perm (h : Interaction.Replaces P P' δ θ i' s ρ) {n : Nat} {i : ι}
    (hi : δ.instances[n]? = some i) {f : Flow Symbol} (hf : (P i).Perm f.clause) :
    ∃ f' : Flow Symbol, (P' (i' n)).Perm f'.clause := by
  have hm₀ : Item.literal ⟨.neg, f.input, f.left⟩ ∈ P i := hf.mem_iff.2 (by simp [Flow.clause])
  have hm₁ : Item.literal ⟨.pos, f.output, f.right⟩ ∈ P i := hf.mem_iff.2 (by simp [Flow.clause])
  have hlen : (P i).length = 2 := hf.length_eq.trans rfl
  obtain ⟨y₀, y₁, hy⟩ : ∃ y₀ y₁, P i = [y₀, y₁] := by
    rcases hc : P i with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, l⟩⟩⟩
    · simp only [hc, List.length_nil] at hlen
      omega
    · simp only [hc, List.length_cons, List.length_nil] at hlen
      omega
    · exact ⟨y₀, y₁, rfl⟩
    · simp only [hc, List.length_cons] at hlen
      omega
  have hor : ∀ x : Item Symbol, x ∈ P i → x = y₀ ∨ x = y₁ := fun x hx => by
    rw [hy] at hx
    exact (List.mem_cons.1 hx).imp_right List.mem_singleton.1
  rcases hor _ hm₀ with e₀ | e₀ <;> rcases hor _ hm₁ with e₁ | e₁
  · cases e₀.trans e₁.symm
  · subst e₀ e₁
    exact flow_replace_literals h hi hy (by decide : Sign.neg ≠ Sign.pos)
  · subst e₀ e₁
    exact flow_replace_literals h hi hy (by decide : Sign.pos ≠ Sign.neg)
  · cases e₀.trans e₁.symm

end ResourceInteraction
end TranscendentalSyntax
