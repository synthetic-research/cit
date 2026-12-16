import TranscendentalSyntax.Staging.Blocks
import TranscendentalSyntax.Interactions.Invariance

/-!
# Contraction

Let `δ` be an interaction over the direct programme `direct Ψ' Ψ`, admissible on `C ⊇ A`,
with its units and blocks as in `Staging/Blocks.lean`. Given, for each block, a piece
`rep k` and an isomorphism from the block to it, the *contraction* replaces each block by
one instance of its piece, keeps each instance of the rest, and attaches each link that is
not inner at the position, in the piece's resolvent, of the occurrence the isomorphism
gives (`Contraction.staged`). This module proves the paper's Lemma 4.6
(`lem:contraction`), items 2 and 3, part of item F36 of its appendix on Lean declarations,
for any pieces `rep : K → Interaction ι` admissible on `A` and solvable:

* `Contraction.iso`: the expansion of the contraction is isomorphic to `δ` (item 3);
* `Contraction.admissible`: when `δ` is solvable, the contraction is admissible on `C`.
  Each link of the contraction joins literals of the same signs and symbols as the link
  of `δ` it comes from, and a solution of `δ` factors on each block through the piece's
  principal unifier (the paper's Fact 2.16, item 1, `fact:F2`, item F33), so the two
  arguments have a common instance;
* `Contraction.solvable`, `Contraction.resolvent_variant`: the contraction is solvable and
  its resolvent is a variant of the resolvent of `δ` (item 2).

A `Contraction` records the choices: which piece each block goes to and through which
isomorphism. The paper chooses isomorphisms `φ_β` in the same way; the contraction
depends on them, and only rigidity makes it independent of them.

The paper states Lemma 4.6 for its star bracketing, where `A` and `C` hold of every
symbol and the pieces are the representatives of the classes of the first stage. Here a
link of `δ` between two instances of the first stage on a symbol outside `A` is not inner:
it joins two pieces, or one piece to itself, in the contraction.
-/

namespace TranscendentalSyntax

universe u u' w v

namespace Staging

open FiniteUnification Interaction

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v}

/-! ### Complementary links from shown items -/

/-- The item an occurrence holding a literal shows under a substitution. -/
theorem itemWith_of_literal {ι₀ : Type u} {P : ι₀ → Clause Symbol} {δ : Interaction ι₀}
    {o : Occurrence} {a : Literal Symbol} (h : δ.literal P o = some a)
    (ρ : Nat → Term Symbol) :
    δ.itemWith P ρ o = some (.literal (a.subst fun y => ρ (slot o.inst y))) := by
  unfold itemWith
  rw [literal_eq_some.1 h, Option.map_some, Item.rename_subst]
  rfl

/-- A link of `δ₁` joins complementary literals with a symbol of `C` when its ends show,
under `ρ₁`, the items that the ends of a link of `δ₂` show under `ρ₂`, when that link joins
complementary literals with a symbol of `C`, and when `ρ₂` solves its equation. -/
theorem complementary_of_itemWith {ι₁ : Type u} {ι₂ : Type u'} {P₁ : ι₁ → Clause Symbol}
    {P₂ : ι₂ → Clause Symbol} {δ₁ : Interaction ι₁} {δ₂ : Interaction ι₂}
    {ρ₁ ρ₂ : Nat → Term Symbol} {C : Symbol → Prop} {l₁ l₂ : Link}
    (hc : ∃ a b, δ₂.literal P₂ l₂.1 = some a ∧ δ₂.literal P₂ l₂.2 = some b ∧ C a.symbol ∧
      a.Complementary b)
    (hsol : ∀ s t, δ₂.argument P₂ l₂.1 = some s → δ₂.argument P₂ l₂.2 = some t →
      s.subst ρ₂ = t.subst ρ₂)
    (h₁ : ∃ x, δ₁.item P₁ l₁.1 = some x) (h₂ : ∃ x, δ₁.item P₁ l₁.2 = some x)
    (e₁ : δ₁.itemWith P₁ ρ₁ l₁.1 = δ₂.itemWith P₂ ρ₂ l₂.1)
    (e₂ : δ₁.itemWith P₁ ρ₁ l₁.2 = δ₂.itemWith P₂ ρ₂ l₂.2) :
    ∃ a b, δ₁.literal P₁ l₁.1 = some a ∧ δ₁.literal P₁ l₁.2 = some b ∧ C a.symbol ∧
      a.Complementary b := by
  obtain ⟨a, b, ha, hb, hC, hab⟩ := hc
  have key : ∀ (o o' : Occurrence) (c : Literal Symbol), δ₂.literal P₂ o' = some c →
      (∃ x, δ₁.item P₁ o = some x) → δ₁.itemWith P₁ ρ₁ o = δ₂.itemWith P₂ ρ₂ o' →
      ∃ c', δ₁.literal P₁ o = some c' ∧
        c'.subst (fun y => ρ₁ (slot o.inst y)) = c.subst (fun y => ρ₂ (slot o'.inst y)) := by
    intro o o' c hc ⟨x, hx⟩ he
    rw [itemWith_of_literal hc] at he
    unfold itemWith at he
    rw [hx, Option.map_some, Item.rename_subst] at he
    obtain ⟨c', rfl, hc'⟩ := Item.subst_eq_literal (Option.some.inj he)
    exact ⟨c', literal_eq_some.2 hx, hc'.symm⟩
  obtain ⟨a', ha', ea⟩ := key _ _ a ha h₁ e₁
  obtain ⟨b', hb', eb⟩ := key _ _ b hb h₂ e₂
  have hs : (a.arg.rename (slot l₂.1.inst)).subst ρ₂ = (b.arg.rename (slot l₂.2.inst)).subst ρ₂ :=
    hsol _ _ (by simp [argument, ha]) (by simp [argument, hb])
  rw [Term.subst_rename, Term.subst_rename] at hs
  have hsa := congrArg Literal.sign ea
  have hya := congrArg Literal.symbol ea
  have hra := congrArg Literal.arg ea
  have hsb := congrArg Literal.sign eb
  have hyb := congrArg Literal.symbol eb
  have hrb := congrArg Literal.arg eb
  simp only [Literal.subst_sign, Literal.subst_symbol, Literal.subst_arg] at hsa hya hra hsb hyb hrb
  refine ⟨a', b', ha', hb', hya ▸ hC, ?_, ?_, fun y => ρ₁ (slot l₁.1.inst y),
    fun y => ρ₁ (slot l₁.2.inst y), ?_⟩
  · rw [hsa, hsb]
    exact hab.1
  · rw [hya, hyb]
    exact hab.2.1
  · rw [hra, hrb]
    exact hs

/-! ### Contractions -/

section Contraction

variable (Ψ' : ι' → Clause Symbol) (Ψ : ι → Clause Symbol) (A : Symbol → Prop)
  (rep : K → Interaction ι) (δ : Interaction (ι' ⊕ ι))

/-- A contraction of `δ`: for each unit, an instance of the staged programme and the maps
that carry the unit onto it. An instance of the rest stays itself; a block goes to a piece
through an isomorphism. -/
structure Contraction where
  /-- The staged instance of the unit that an instance starts. -/
  pick : Nat → ι' ⊕ K
  /-- The map from the places of a unit to the instances of its piece. -/
  fwd : Nat → Nat → Nat
  /-- The map back. -/
  bwd : Nat → Nat → Nat
  pick_inl : ∀ s j, δ.instances[s]? = some (.inl j) → pick s = .inl j
  fwd_inl : ∀ s j, δ.instances[s]? = some (.inl j) → fwd s 0 = 0
  bwd_inl : ∀ s j, δ.instances[s]? = some (.inl j) → bwd s 0 = 0
  inr : ∀ s i, δ.instances[s]? = some (.inr i) → Starts Ψ' Ψ A δ s →
    ∃ k, pick s = .inr k ∧
      ∃ e : Iso (blockOf Ψ' Ψ A δ s) (rep k), e.toFun = fwd s ∧ e.invFun = bwd s

variable {Ψ' Ψ A rep δ}

namespace Contraction

variable (c : Contraction Ψ' Ψ A rep δ)

/-- Where an occurrence of `δ` goes in the contraction: to the instance of its unit, at its
own position if the unit is an instance of the rest, and otherwise at the position, in the
piece's resolvent, of the occurrence the isomorphism gives. -/
noncomputable def occ (o : Occurrence) : Occurrence :=
  ⟨unitIndex Ψ' Ψ A δ (lead Ψ' Ψ A δ o.inst),
    match c.pick (lead Ψ' Ψ A δ o.inst) with
    | .inl _ => o.pos
    | .inr k => ((rep k).unlinked Ψ).idxOf
        ⟨c.fwd (lead Ψ' Ψ A δ o.inst) (place Ψ' Ψ A δ (lead Ψ' Ψ A δ o.inst) o.inst), o.pos⟩⟩

/-- The contraction: one instance for each unit, and the links of `δ` that are not inner. -/
noncomputable def contracted : Interaction (ι' ⊕ K) where
  instances := (starters Ψ' Ψ A δ).map c.pick
  links := (δ.links.filter fun l => !innerTest Ψ' Ψ A δ l).map fun l => (c.occ l.1, c.occ l.2)

/-- Instance `n` of `δ` goes to the place, in the block of its unit in the expansion, that
the unit's map gives. -/
noncomputable def toFun (n : Nat) : Nat :=
  offset rep c.contracted (unitIndex Ψ' Ψ A δ (lead Ψ' Ψ A δ n)) +
    c.fwd (lead Ψ' Ψ A δ n) (place Ψ' Ψ A δ (lead Ψ' Ψ A δ n) n)

/-- An instance of the expansion goes back to the instance of `δ` at the place that the
unit's map back gives. -/
noncomputable def invFun (N : Nat) : Nat :=
  (unitOf Ψ' Ψ A δ ((starters Ψ' Ψ A δ)[(locate (widths rep c.contracted) N).1]?.getD 0))[
      c.bwd ((starters Ψ' Ψ A δ)[(locate (widths rep c.contracted) N).1]?.getD 0)
        (locate (widths rep c.contracted) N).2]?.getD 0

theorem length_contracted : c.contracted.instances.length = (starters Ψ' Ψ A δ).length :=
  List.length_map _

theorem getElem?_contracted {s : Nat} (hs : s < δ.instances.length) (h : Starts Ψ' Ψ A δ s) :
    c.contracted.instances[unitIndex Ψ' Ψ A δ s]? = some (c.pick s) := by
  show ((starters Ψ' Ψ A δ).map c.pick)[unitIndex Ψ' Ψ A δ s]? = _
  rw [List.getElem?_map, getElem?_starters hs h, Option.map_some]

theorem mem_contracted_links {l : Link} :
    l ∈ c.contracted.links ↔ ∃ l' ∈ δ.links, ¬ Inner Ψ' Ψ A δ l' ∧ l = (c.occ l'.1, c.occ l'.2) := by
  show l ∈ List.map _ (List.filter _ _) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨l', hl', rfl⟩
    obtain ⟨hl', hn⟩ := List.mem_filter.1 hl'
    refine ⟨l', hl', fun hi => ?_, rfl⟩
    rw [innerTest_eq_true.2 hi] at hn
    cases hn
  · rintro ⟨l', hl', hn, rfl⟩
    refine ⟨l', List.mem_filter.2 ⟨hl', ?_⟩, rfl⟩
    cases h : innerTest Ψ' Ψ A δ l'
    · rfl
    · exact absurd (innerTest_eq_true.1 h) hn

/-! #### The maps of a unit -/

/-- The maps of the unit that `s` starts are inverse between its places and the instances
of its block in the expansion. -/
theorem unit_maps {s : Nat} (hs : s < δ.instances.length) (h : Starts Ψ' Ψ A δ s) :
    (∀ a < (unitOf Ψ' Ψ A δ s).length,
      c.fwd s a < width rep (c.pick s) ∧ c.bwd s (c.fwd s a) = a) ∧
    (∀ b < width rep (c.pick s),
      c.bwd s b < (unitOf Ψ' Ψ A δ s).length ∧ c.fwd s (c.bwd s b) = b) := by
  obtain ⟨x, hx⟩ : ∃ x, δ.instances[s]? = some x := ⟨_, List.getElem?_eq_getElem hs⟩
  cases x with
  | inl j =>
      rw [c.pick_inl s j hx, width_inl]
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · rw [(lt_length_unitOf_inl hx).1 ha, c.fwd_inl s j hx, c.bwd_inl s j hx]
        exact ⟨Nat.one_pos, rfl⟩
      · obtain rfl : b = 0 := by omega
        rw [c.bwd_inl s j hx, c.fwd_inl s j hx]
        exact ⟨(lt_length_unitOf_inl hx).2 rfl, rfl⟩
  | inr i =>
      obtain ⟨k, hk, e, hf, hb⟩ := c.inr s i hx h
      have hlen := length_blockOf (Ψ' := Ψ') (Ψ := Ψ) (A := A) ⟨i, hx⟩
      rw [hk, width_inr, ← hf, ← hb]
      refine ⟨fun a ha => ?_, fun b hb' => ?_⟩
      · rw [← hlen] at ha
        exact ⟨e.toFun_lt a ha, e.left_inv a ha⟩
      · exact ⟨hlen ▸ e.invFun_lt b hb', e.right_inv b hb'⟩

/-- The facts about the unit of an instance that the isomorphism uses. -/
theorem lead_facts {n : Nat} (hn : n < δ.instances.length) :
    lead Ψ' Ψ A δ n < δ.instances.length ∧ Starts Ψ' Ψ A δ (lead Ψ' Ψ A δ n) ∧
      Same Ψ' Ψ A δ (lead Ψ' Ψ A δ n) n ∧
      place Ψ' Ψ A δ (lead Ψ' Ψ A δ n) n < (unitOf Ψ' Ψ A δ (lead Ψ' Ψ A δ n)).length := by
  obtain ⟨h1, h2, h3⟩ := lead_spec (Ψ' := Ψ') (Ψ := Ψ) (A := A) hn
  exact ⟨h1, h3, h2, place_lt_length hn h2⟩

theorem toFun_lt {n : Nat} (hn : n < δ.instances.length) :
    c.toFun n < (expand Ψ rep c.contracted).instances.length := by
  obtain ⟨h1, h2, -, h4⟩ := lead_facts hn
  exact offset_add_lt_length (c.getElem?_contracted h1 h2) ((c.unit_maps h1 h2).1 _ h4).1

theorem locate_toFun {n : Nat} (hn : n < δ.instances.length) :
    locate (widths rep c.contracted) (c.toFun n) =
      (unitIndex Ψ' Ψ A δ (lead Ψ' Ψ A δ n),
        c.fwd (lead Ψ' Ψ A δ n) (place Ψ' Ψ A δ (lead Ψ' Ψ A δ n) n)) := by
  obtain ⟨h1, h2, -, h4⟩ := lead_facts hn
  exact locate_offset rep (c.getElem?_contracted h1 h2) ((c.unit_maps h1 h2).1 _ h4).1

theorem invFun_toFun {n : Nat} (hn : n < δ.instances.length) : c.invFun (c.toFun n) = n := by
  obtain ⟨h1, h2, h3, h4⟩ := lead_facts hn
  unfold invFun
  rw [c.locate_toFun hn]
  rw [getElem?_starters h1 h2, Option.getD_some, ((c.unit_maps h1 h2).1 _ h4).2,
    getElem?_unitOf_place hn h3, Option.getD_some]

/-- Each instance of the expansion is at a place of the block of a unit. -/
theorem exists_unit {N : Nat} (hN : N < (expand Ψ rep c.contracted).instances.length) :
    ∃ s, s < δ.instances.length ∧ Starts Ψ' Ψ A δ s ∧ ∃ b, b < width rep (c.pick s) ∧
      N = offset rep c.contracted (unitIndex Ψ' Ψ A δ s) + b := by
  obtain ⟨u, x, hx, b, hb, rfl⟩ := exists_block hN
  have hu := (List.getElem?_eq_some_iff.1 hx).1
  rw [length_contracted] at hu
  obtain ⟨s, hs, hsN, hst, rfl⟩ := getElem?_starters_of_lt hu
  have hx' := c.getElem?_contracted hsN hst
  rw [hx] at hx'
  cases hx'
  exact ⟨s, hsN, hst, b, hb, rfl⟩

theorem invFun_unit {s b : Nat} (hs : s < δ.instances.length) (h : Starts Ψ' Ψ A δ s)
    (hb : b < width rep (c.pick s)) :
    c.invFun (offset rep c.contracted (unitIndex Ψ' Ψ A δ s) + b) =
      (unitOf Ψ' Ψ A δ s)[c.bwd s b]?.getD 0 := by
  unfold invFun
  rw [locate_offset rep (c.getElem?_contracted hs h) hb]
  rw [getElem?_starters hs h, Option.getD_some]

theorem invFun_lt {N : Nat} (hN : N < (expand Ψ rep c.contracted).instances.length) :
    c.invFun N < δ.instances.length := by
  obtain ⟨s, hs, h, b, hb, rfl⟩ := c.exists_unit hN
  rw [c.invFun_unit hs h hb]
  obtain ⟨m, hm, hmN, -, -⟩ := getElem?_unitOf ((c.unit_maps hs h).2 b hb).1
  rw [hm, Option.getD_some]
  exact hmN

theorem toFun_invFun {N : Nat} (hN : N < (expand Ψ rep c.contracted).instances.length) :
    c.toFun (c.invFun N) = N := by
  obtain ⟨s, hs, h, b, hb, rfl⟩ := c.exists_unit hN
  rw [c.invFun_unit hs h hb]
  obtain ⟨hlt, hfb⟩ := (c.unit_maps hs h).2 b hb
  obtain ⟨m, hm, hmN, hsm, hp⟩ := getElem?_unitOf hlt
  rw [hm, Option.getD_some]
  unfold toFun
  rw [lead_eq_of_starts h hsm hmN, hp, hfb]

theorem label {n : Nat} (hn : n < δ.instances.length) :
    (expand Ψ rep c.contracted).instances[c.toFun n]? = δ.instances[n]? := by
  obtain ⟨h1, h2, h3, h4⟩ := lead_facts hn
  unfold toFun
  rw [getElem?_expand (c.getElem?_contracted h1 h2) ((c.unit_maps h1 h2).1 _ h4).1]
  obtain ⟨x, hx⟩ : ∃ x, δ.instances[lead Ψ' Ψ A δ n]? = some x :=
    ⟨_, List.getElem?_eq_getElem h1⟩
  cases x with
  | inl j =>
      have hn' := (same_inl_iff hx).1 h3
      have h0 : place Ψ' Ψ A δ (lead Ψ' Ψ A δ n) n = 0 :=
        calc place Ψ' Ψ A δ (lead Ψ' Ψ A δ n) n
            = place Ψ' Ψ A δ (lead Ψ' Ψ A δ n) (lead Ψ' Ψ A δ n) := by rw [← hn']
          _ = 0 := place_self_of_starts h2
      rw [c.pick_inl _ j hx, h0, c.fwd_inl _ j hx, hn', hx]
      rfl
  | inr i =>
      obtain ⟨k, hk, e, hf, -⟩ := c.inr _ i hx h2
      obtain ⟨i', hi'⟩ := IsInr.of_same ⟨i, hx⟩ h3
      rw [hk, ← hf, hi']
      show ((rep k).instances.map Sum.inr)[e.toFun _]? = _
      rw [List.getElem?_map, e.label _ (by rw [length_blockOf ⟨i, hx⟩]; exact h4),
        getElem?_blockOf_place ⟨i, hx⟩ h3 hi']
      rfl

/-! #### Where the links that are not inner go -/

variable {C : Symbol → Prop}

/-- At an occurrence of a link that is not inner, at an instance of a block, the
occurrence the isomorphism gives is an unlinked occurrence of the piece. -/
theorem mem_unlinked_of_not_inner (hδ : δ.Admissible (direct Ψ' Ψ) C) {l : Link}
    (hl : l ∈ δ.links) (hni : ¬ Inner Ψ' Ψ A δ l) {o : Occurrence} (ho : o = l.1 ∨ o = l.2)
    {i : ι} (hi : δ.instances[lead Ψ' Ψ A δ o.inst]? = some (.inr i)) {k : K}
    (e : Iso (blockOf Ψ' Ψ A δ (lead Ψ' Ψ A δ o.inst)) (rep k)) :
    (toBlock Ψ' Ψ A δ (lead Ψ' Ψ A δ o.inst) o).relabel e.toFun ∈ (rep k).unlinked Ψ := by
  have hoN := Admissible.inst_lt_of_mem_endpoints hδ (mem_endpoints.2 ⟨l, hl, ho⟩)
  obtain ⟨-, h2, h3, h4⟩ := lead_facts (Ψ' := Ψ') (Ψ := Ψ) (A := A) hoN
  have hs : IsInr δ (lead Ψ' Ψ A δ o.inst) := ⟨i, hi⟩
  rw [e.relabel_mem_unlinked_iff Ψ (by rw [length_blockOf hs]; exact h4), mem_unlinked_iff]
  refine ⟨?_, fun hmem => ?_⟩
  · obtain ⟨x, hx⟩ := hδ.exists_item (mem_endpoints.2 ⟨l, hl, ho⟩)
    exact ⟨x, by rw [toBlock, item_blockOf hs h3]; exact hx⟩
  · obtain ⟨l', hl', hi', ho'⟩ := (mem_endpoints_blockOf hoN h3).1 hmem
    exact hni (link_eq_of_mem hδ.disjoint hl hl' ho ho' ▸ hi')

/-- An occurrence of a link that is not inner goes, through the contraction and its
expansion, where the isomorphism sends it. -/
theorem image_occ (hδ : δ.Admissible (direct Ψ' Ψ) C) {l : Link} (hl : l ∈ δ.links)
    (hni : ¬ Inner Ψ' Ψ A δ l) {o : Occurrence} (ho : o = l.1 ∨ o = l.2) :
    image Ψ rep c.contracted (c.occ o) = o.relabel c.toFun := by
  have hoN := Admissible.inst_lt_of_mem_endpoints hδ (mem_endpoints.2 ⟨l, hl, ho⟩)
  obtain ⟨h1, h2, h3, -⟩ := lead_facts (Ψ' := Ψ') (Ψ := Ψ) (A := A) hoN
  have hst := c.getElem?_contracted h1 h2
  obtain ⟨x, hx⟩ : ∃ x, δ.instances[lead Ψ' Ψ A δ o.inst]? = some x :=
    ⟨_, List.getElem?_eq_getElem h1⟩
  cases x with
  | inl j =>
      have hpick := c.pick_inl _ j hx
      rw [hpick] at hst
      have hn' := (same_inl_iff hx).1 h3
      have hocc : c.occ o = ⟨unitIndex Ψ' Ψ A δ (lead Ψ' Ψ A δ o.inst), o.pos⟩ := by
        simp only [occ, hpick]
      have h0 : place Ψ' Ψ A δ (lead Ψ' Ψ A δ o.inst) o.inst = 0 :=
        calc place Ψ' Ψ A δ (lead Ψ' Ψ A δ o.inst) o.inst
            = place Ψ' Ψ A δ (lead Ψ' Ψ A δ o.inst) (lead Ψ' Ψ A δ o.inst) := by rw [← hn']
          _ = 0 := place_self_of_starts h2
      rw [hocc, image_inl hst]
      simp only [Occurrence.relabel, toFun]
      rw [h0, c.fwd_inl _ j hx, Nat.add_zero]
  | inr i =>
      obtain ⟨k, hk, e, hf, -⟩ := c.inr _ i hx h2
      rw [hk] at hst
      have hu := mem_unlinked_of_not_inner hδ hl hni ho hx e
      rw [hf] at hu
      have hocc : c.occ o = ⟨unitIndex Ψ' Ψ A δ (lead Ψ' Ψ A δ o.inst),
          ((rep k).unlinked Ψ).idxOf ((toBlock Ψ' Ψ A δ (lead Ψ' Ψ A δ o.inst) o).relabel
            (c.fwd (lead Ψ' Ψ A δ o.inst)))⟩ := by
        simp only [occ, hk]
        rfl
      have hidx : ((rep k).unlinked Ψ)[((rep k).unlinked Ψ).idxOf
          ((toBlock Ψ' Ψ A δ (lead Ψ' Ψ A δ o.inst) o).relabel
            (c.fwd (lead Ψ' Ψ A δ o.inst)))]? =
          some ((toBlock Ψ' Ψ A δ (lead Ψ' Ψ A δ o.inst) o).relabel
            (c.fwd (lead Ψ' Ψ A δ o.inst))) := by
        rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hu), List.getElem_idxOf]
      rw [hocc, image_inr hst hidx]
      rfl

/-- The staged interaction has an item at each end of its links. -/
theorem item_occ (hδ : δ.Admissible (direct Ψ' Ψ) C) [DecidableEq Symbol] {l : Link}
    (hl : l ∈ δ.links) (hni : ¬ Inner Ψ' Ψ A δ l) {o : Occurrence} (ho : o = l.1 ∨ o = l.2) :
    ∃ x, c.contracted.item (Staging.staged Ψ' Ψ rep) (c.occ o) = some x := by
  have hoN := Admissible.inst_lt_of_mem_endpoints hδ (mem_endpoints.2 ⟨l, hl, ho⟩)
  obtain ⟨h1, h2, h3, -⟩ := lead_facts (Ψ' := Ψ') (Ψ := Ψ) (A := A) hoN
  have hst := c.getElem?_contracted h1 h2
  obtain ⟨x, hx⟩ : ∃ x, δ.instances[lead Ψ' Ψ A δ o.inst]? = some x :=
    ⟨_, List.getElem?_eq_getElem h1⟩
  cases x with
  | inl j =>
      have hpick := c.pick_inl _ j hx
      rw [hpick] at hst
      have hn' := (same_inl_iff hx).1 h3
      have hocc : c.occ o = ⟨unitIndex Ψ' Ψ A δ (lead Ψ' Ψ A δ o.inst), o.pos⟩ := by
        simp only [occ, hpick]
      rw [hocc, item_staged_inl hst]
      obtain ⟨y, hy⟩ := hδ.exists_item (mem_endpoints.2 ⟨l, hl, ho⟩)
      obtain ⟨z, hz, hp⟩ := item_eq_some.1 hy
      rw [hn', hx] at hz
      cases hz
      exact ⟨y, hp⟩
  | inr i =>
      obtain ⟨k, hk, e, hf, -⟩ := c.inr _ i hx h2
      rw [hk] at hst
      have hu := mem_unlinked_of_not_inner hδ hl hni ho hx e
      rw [hf] at hu
      have hocc : c.occ o = ⟨unitIndex Ψ' Ψ A δ (lead Ψ' Ψ A δ o.inst),
          ((rep k).unlinked Ψ).idxOf ((toBlock Ψ' Ψ A δ (lead Ψ' Ψ A δ o.inst) o).relabel
            (c.fwd (lead Ψ' Ψ A δ o.inst)))⟩ := by
        simp only [occ, hk]
        rfl
      rw [hocc, item_staged_inr hst]
      have hlt := List.idxOf_lt_length_of_mem hu
      rw [← length_resolventWith Ψ (rep k) (pieceUnifier Ψ rep k), ← resolvent_eq_pieceUnifier]
        at hlt
      exact ⟨_, List.getElem?_eq_getElem hlt⟩

/-! #### The isomorphism -/

/-- **Lemma 4.6, item 3.** The expansion of the contraction is isomorphic to `δ`. -/
noncomputable def iso (hδ : δ.Admissible (direct Ψ' Ψ) C)
    (hrep : ∀ k, (rep k).Admissible Ψ A) : Iso δ (expand Ψ rep c.contracted) where
  toFun := c.toFun
  invFun := c.invFun
  toFun_lt _ hn := c.toFun_lt hn
  invFun_lt _ hN := c.invFun_lt hN
  left_inv _ hn := c.invFun_toFun hn
  right_inv _ hN := c.toFun_invFun hN
  label _ hn := c.label hn
  links_fwd := by
    intro l hl
    by_cases hi : Inner Ψ' Ψ A δ l
    · have h12 := same_of_inner hl hi
      have h1N := hi.1.lt
      obtain ⟨hs1, hs2, hs3, -⟩ := lead_facts (Ψ' := Ψ') (Ψ := Ψ) (A := A) h1N
      have hlead2 := lead_congr (Ψ' := Ψ') (Ψ := Ψ) (A := A) h1N h12
      obtain ⟨i, hx⟩ := (hi.1).of_same hs3.symm
      obtain ⟨k, hk, e, hf, -⟩ := c.inr _ i hx hs2
      have hlink : (toBlock Ψ' Ψ A δ (lead Ψ' Ψ A δ l.1.inst) l.1,
          toBlock Ψ' Ψ A δ (lead Ψ' Ψ A δ l.1.inst) l.2) ∈
            (blockOf Ψ' Ψ A δ (lead Ψ' Ψ A δ l.1.inst)).links :=
        mem_blockOf_links.2 ⟨l, hl, hi, hs3, rfl⟩
      have hst := c.getElem?_contracted hs1 hs2
      rw [hk] at hst
      have hcopy : ∀ l' ∈ (rep k).links,
          shiftLink (offset rep c.contracted (unitIndex Ψ' Ψ A δ (lead Ψ' Ψ A δ l.1.inst))) l' ∈
            (expand Ψ rep c.contracted).links := fun l' hl' =>
        List.mem_append_left _ (mem_copyLinks.2 ⟨_, k, hst, l', hl', rfl⟩)
      have he1 : (toBlock Ψ' Ψ A δ (lead Ψ' Ψ A δ l.1.inst) l.1).relabel e.toFun =
          ⟨c.fwd (lead Ψ' Ψ A δ l.1.inst) (place Ψ' Ψ A δ (lead Ψ' Ψ A δ l.1.inst) l.1.inst),
            l.1.pos⟩ := by
        rw [hf]
        rfl
      have he2 : (toBlock Ψ' Ψ A δ (lead Ψ' Ψ A δ l.1.inst) l.2).relabel e.toFun =
          ⟨c.fwd (lead Ψ' Ψ A δ l.2.inst) (place Ψ' Ψ A δ (lead Ψ' Ψ A δ l.2.inst) l.2.inst),
            l.2.pos⟩ := by
        rw [hf, hlead2]
        rfl
      have hto1 : l.1.relabel c.toFun = ⟨offset rep c.contracted
          (unitIndex Ψ' Ψ A δ (lead Ψ' Ψ A δ l.1.inst)) +
            c.fwd (lead Ψ' Ψ A δ l.1.inst)
              (place Ψ' Ψ A δ (lead Ψ' Ψ A δ l.1.inst) l.1.inst), l.1.pos⟩ := rfl
      have hto2 : l.2.relabel c.toFun = ⟨offset rep c.contracted
          (unitIndex Ψ' Ψ A δ (lead Ψ' Ψ A δ l.1.inst)) +
            c.fwd (lead Ψ' Ψ A δ l.2.inst)
              (place Ψ' Ψ A δ (lead Ψ' Ψ A δ l.2.inst) l.2.inst), l.2.pos⟩ := by
        show (⟨c.toFun l.2.inst, l.2.pos⟩ : Occurrence) = _
        unfold toFun
        rw [hlead2]
      rcases e.links_fwd _ hlink with h | h
      · left
        have := hcopy _ h
        rw [he1, he2] at this
        rw [hto1, hto2]
        exact this
      · right
        have := hcopy _ h
        rw [he1, he2] at this
        rw [hto1, hto2]
        exact this
    · left
      have hm : (c.occ l.1, c.occ l.2) ∈ c.contracted.links :=
        c.mem_contracted_links.2 ⟨l, hl, hi, rfl⟩
      have := List.mem_append_right (copyLinks rep c.contracted)
        (List.mem_map.2 ⟨_, hm, rfl⟩ :
          (image Ψ rep c.contracted (c.occ l.1), image Ψ rep c.contracted (c.occ l.2)) ∈
            c.contracted.links.map fun l => (image Ψ rep c.contracted l.1, image Ψ rep c.contracted l.2))
      rw [c.image_occ hδ hl hi (Or.inl rfl), c.image_occ hδ hl hi (Or.inr rfl)] at this
      exact this
  links_bwd := by
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨u, k, hk, l', hl', rfl⟩ := mem_copyLinks.1 hl
      have hu := (List.getElem?_eq_some_iff.1 hk).1
      rw [length_contracted] at hu
      obtain ⟨s, -, hsN, hst, rfl⟩ := getElem?_starters_of_lt hu
      have hk' := c.getElem?_contracted hsN hst
      rw [hk] at hk'
      obtain ⟨x, hx⟩ : ∃ x, δ.instances[s]? = some x := ⟨_, List.getElem?_eq_getElem hsN⟩
      cases x with
      | inl j =>
          rw [c.pick_inl s j hx] at hk'
          cases hk'
      | inr i =>
          obtain ⟨k', hk'', e, -, hb⟩ := c.inr s i hx hst
          rw [hk''] at hk'
          cases hk'
          have hv1 := (hrep k).inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨l', hl', Or.inl rfl⟩)
          have hv2 := (hrep k).inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨l', hl', Or.inr rfl⟩)
          have hw : width rep (c.pick s) = (rep k).instances.length := by rw [hk'', width_inr]
          have hback : ∀ v : Occurrence, v.inst < (rep k).instances.length →
              (v.relabel (offset rep c.contracted (unitIndex Ψ' Ψ A δ s) + ·)).relabel c.invFun =
                ⟨(unitOf Ψ' Ψ A δ s)[e.invFun v.inst]?.getD 0, v.pos⟩ := by
            intro v hv
            show (⟨c.invFun (offset rep c.contracted (unitIndex Ψ' Ψ A δ s) + v.inst), v.pos⟩ :
              Occurrence) = _
            rw [c.invFun_unit hsN hst (hw ▸ hv), ← hb]
          have hblock : ∀ l'' ∈ (blockOf Ψ' Ψ A δ s).links,
              δ.Linked (⟨(unitOf Ψ' Ψ A δ s)[l''.1.inst]?.getD 0, l''.1.pos⟩)
                (⟨(unitOf Ψ' Ψ A δ s)[l''.2.inst]?.getD 0, l''.2.pos⟩) := by
            intro l'' hl''
            obtain ⟨m, hm, hmi, hsm, rfl⟩ := mem_blockOf_links.1 hl''
            have hs2 := hsm.trans (same_of_inner hm hmi)
            left
            simp only [toBlock]
            rw [getElem?_unitOf_place hmi.1.lt hsm, getElem?_unitOf_place hmi.2.1.lt hs2]
            exact hm
          simp only [shiftLink]
          rw [hback _ hv1, hback _ hv2]
          rcases e.links_bwd l' hl' with h | h
          · exact hblock _ h
          · exact (hblock _ h).symm
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      obtain ⟨l'', hl'', hni, rfl⟩ := c.mem_contracted_links.1 hl'
      left
      simp only
      rw [c.image_occ hδ hl'' hni (Or.inl rfl), c.image_occ hδ hl'' hni (Or.inr rfl)]
      have h1 := Admissible.inst_lt_of_mem_endpoints hδ (mem_endpoints.2 ⟨l'', hl'', Or.inl rfl⟩)
      have h2 := Admissible.inst_lt_of_mem_endpoints hδ (mem_endpoints.2 ⟨l'', hl'', Or.inr rfl⟩)
      have e1 : (l''.1.relabel c.toFun).relabel c.invFun = l''.1 := by
        show (⟨c.invFun (c.toFun l''.1.inst), l''.1.pos⟩ : Occurrence) = _
        rw [c.invFun_toFun h1]
      have e2 : (l''.2.relabel c.toFun).relabel c.invFun = l''.2 := by
        show (⟨c.invFun (c.toFun l''.2.inst), l''.2.pos⟩ : Occurrence) = _
        rw [c.invFun_toFun h2]
      rw [e1, e2]
      exact hl''

theorem iso_toFun (hδ : δ.Admissible (direct Ψ' Ψ) C) (hrep : ∀ k, (rep k).Admissible Ψ A) :
    (c.iso hδ hrep).toFun = c.toFun := rfl

/-! #### The contraction is accepted -/

/-- Mapping a list by two functions that agree on its members. -/
private theorem flatMap_congr_mem {α β : Type _} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
      rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
        flatMap_congr_mem (fun b hb => h b (by simp [hb]))]

theorem not_inner_of_mem_filter {l : Link}
    (hl : l ∈ δ.links.filter fun l => !innerTest Ψ' Ψ A δ l) :
    l ∈ δ.links ∧ ¬ Inner Ψ' Ψ A δ l := by
  obtain ⟨hl, hn⟩ := List.mem_filter.1 hl
  refine ⟨hl, fun hi => ?_⟩
  rw [innerTest_eq_true.2 hi] at hn
  cases hn

theorem endpoints_contracted :
    c.contracted.endpoints = (δ.links.filter fun l => !innerTest Ψ' Ψ A δ l).flatMap
      fun l => [c.occ l.1, c.occ l.2] := by
  simp [Interaction.endpoints, contracted, List.flatMap_map]

/-- No occurrence of the contraction is in two links. -/
theorem nodup_endpoints_contracted (hδ : δ.Admissible (direct Ψ' Ψ) C)
    (hrep : ∀ k, (rep k).Admissible Ψ A) : c.contracted.endpoints.Nodup := by
  have hsub : ((δ.links.filter fun l => !innerTest Ψ' Ψ A δ l).flatMap
      fun l => [l.1, l.2]).Sublist δ.endpoints := sublist_flatMap _ List.filter_sublist
  have hmap : c.contracted.endpoints.map (image Ψ rep c.contracted) =
      ((δ.links.filter fun l => !innerTest Ψ' Ψ A δ l).flatMap fun l => [l.1, l.2]).map
        (Occurrence.relabel c.toFun) := by
    rw [c.endpoints_contracted, List.map_flatMap, List.map_flatMap]
    apply flatMap_congr_mem
    intro l hl
    obtain ⟨hl, hni⟩ := not_inner_of_mem_filter hl
    simp [c.image_occ hδ hl hni (Or.inl rfl), c.image_occ hδ hl hni (Or.inr rfl)]
  have hnd := nodup_map_of_injOn (f := Occurrence.relabel c.toFun) (hsub.nodup hδ.disjoint)
    fun a ha b hb hab => (c.iso hδ hrep).relabel_injective
      (hδ.inst_lt_of_mem_endpoints (hsub.subset ha))
      (hδ.inst_lt_of_mem_endpoints (hsub.subset hb)) hab
  rw [← hmap] at hnd
  exact List.Pairwise.of_map _ (fun a b h hab => h (congrArg _ hab)) hnd

/-- The contraction is connected: a path of `δ` passes through units joined by links that
are not inner. -/
theorem reaches_contracted (hδ : δ.Admissible (direct Ψ' Ψ) C) :
    ∀ u < c.contracted.instances.length, c.contracted.Reaches 0 u := by
  intro u hu
  rw [length_contracted] at hu
  obtain ⟨s, -, hsN, hst, rfl⟩ := getElem?_starters_of_lt hu
  have hN : 0 < δ.instances.length := by omega
  have hf : ∀ n m, δ.Adjacent n m → c.contracted.Reaches
      (unitIndex Ψ' Ψ A δ (lead Ψ' Ψ A δ n)) (unitIndex Ψ' Ψ A δ (lead Ψ' Ψ A δ m)) := by
    intro n m ⟨l, hl, hends⟩
    by_cases hi : Inner Ψ' Ψ A δ l
    · have hlead := lead_congr (Ψ' := Ψ') (Ψ := Ψ) (A := A) hi.1.lt (same_of_inner hl hi)
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hlead]
        exact Reaches.refl _
      · rw [hlead]
        exact Reaches.refl _
    · have hm := c.mem_contracted_links.2 ⟨l, hl, hi, rfl⟩
      refine Reaches.single ⟨_, hm, ?_⟩
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  have := Reaches.lift _ hf (hδ.connected s hsN)
  rwa [lead_zero hN, unitIndex_zero, lead_eq_of_starts hst (Same.refl s) hsN] at this

variable [DecidableEq Symbol]

/-- The contraction has an item at each end of its links. -/
theorem exists_item_contracted (hδ : δ.Admissible (direct Ψ' Ψ) C) :
    ∀ o ∈ c.contracted.endpoints, ∃ x, c.contracted.item (Staging.staged Ψ' Ψ rep) o = some x := by
  intro o ho
  obtain ⟨l, hl, ho⟩ := mem_endpoints.1 ho
  obtain ⟨l', hl', hni, rfl⟩ := c.mem_contracted_links.1 hl
  rcases ho with rfl | rfl
  · exact c.item_occ hδ hl' hni (Or.inl rfl)
  · exact c.item_occ hδ hl' hni (Or.inr rfl)

/-- The links of the contraction join complementary literals with a symbol of `C`: a
solution of `δ` factors on each block through the piece's principal unifier. -/
theorem complementary_contracted (hδ : δ.Admissible (direct Ψ' Ψ) C)
    (hsol : δ.Solvable (direct Ψ' Ψ)) (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hreps : ∀ k, (rep k).Solvable Ψ) :
    ∀ l ∈ c.contracted.links, ∃ a b, c.contracted.literal (Staging.staged Ψ' Ψ rep) l.1 = some a ∧
      c.contracted.literal (Staging.staged Ψ' Ψ rep) l.2 = some b ∧ C a.symbol ∧
        a.Complementary b := by
  obtain ⟨σ, hσ⟩ := (c.iso hδ hrep).solvable (direct Ψ' Ψ) hsol
  have hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length :=
    fun k u hu => (hrep k).inst_lt_of_mem_endpoints hu
  obtain ⟨ν, hν⟩ := exists_compatible (fun k => principal_pieceUnifier (hreps k)) hrepv hσ
  intro l hl
  obtain ⟨l', hl', hni, rfl⟩ := c.mem_contracted_links.1 hl
  obtain ⟨x₁, hx₁⟩ := c.item_occ hδ hl' hni (Or.inl rfl)
  obtain ⟨x₂, hx₂⟩ := c.item_occ hδ hl' hni (Or.inr rfl)
  have himg : (image Ψ rep c.contracted (c.occ l'.1), image Ψ rep c.contracted (c.occ l'.2)) ∈
      (expand Ψ rep c.contracted).links :=
    List.mem_append_right _ (List.mem_map.2 ⟨_, hl, rfl⟩)
  refine complementary_of_itemWith (ρ₁ := ν) ?_ (solves_equations_iff.1 hσ _ himg)
    ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ (itemWith_image hν hx₁).symm (itemWith_image hν hx₂).symm
  obtain ⟨a, b, ha, hb, hC, hab⟩ := hδ.complementary l' hl'
  have h1 := hδ.inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨l', hl', Or.inl rfl⟩)
  have h2 := hδ.inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨l', hl', Or.inr rfl⟩)
  refine ⟨a, b, ?_, ?_, hC, hab⟩
  · show (expand Ψ rep c.contracted).literal (direct Ψ' Ψ) (image Ψ rep c.contracted
      (c.occ l'.1)) = some a
    rw [c.image_occ hδ hl' hni (Or.inl rfl), ← c.iso_toFun hδ hrep,
      (c.iso hδ hrep).literal_relabel (direct Ψ' Ψ) h1]
    exact ha
  · show (expand Ψ rep c.contracted).literal (direct Ψ' Ψ) (image Ψ rep c.contracted
      (c.occ l'.2)) = some b
    rw [c.image_occ hδ hl' hni (Or.inr rfl), ← c.iso_toFun hδ hrep,
      (c.iso hδ hrep).literal_relabel (direct Ψ' Ψ) h2]
    exact hb

/-- **Lemma 4.6, item 2 (admissibility).** The contraction of a solvable interaction
admissible on `C` is admissible on `C`. -/
theorem admissible (hδ : δ.Admissible (direct Ψ' Ψ) C) (hsol : δ.Solvable (direct Ψ' Ψ))
    (hrep : ∀ k, (rep k).Admissible Ψ A) (hreps : ∀ k, (rep k).Solvable Ψ) :
    c.contracted.Admissible (Staging.staged Ψ' Ψ rep) C where
  nonempty := by
    intro h
    have hz : (starters Ψ' Ψ A δ).length = 0 := by
      rw [← length_contracted c, h]
      rfl
    have := unitIndex_lt (Ψ' := Ψ') (Ψ := Ψ) (A := A) (List.length_pos_iff.2 hδ.nonempty)
      starts_zero
    omega
  complementary := c.complementary_contracted hδ hsol hrep hreps
  disjoint := c.nodup_endpoints_contracted hδ hrep
  connected := c.reaches_contracted hδ

/-- **Lemma 4.6, item 2 (solvability).** The contraction of a solvable interaction is
solvable. -/
theorem solvable (hδ : δ.Admissible (direct Ψ' Ψ) C) (hsol : δ.Solvable (direct Ψ' Ψ))
    (hrep : ∀ k, (rep k).Admissible Ψ A) (hreps : ∀ k, (rep k).Solvable Ψ) :
    c.contracted.Solvable (Staging.staged Ψ' Ψ rep) :=
  (solvable_expand_iff (c.exists_item_contracted hδ) hreps
    (fun k _ hu => (hrep k).inst_lt_of_mem_endpoints hu)).1
      ((c.iso hδ hrep).solvable (direct Ψ' Ψ) hsol)

/-- **Lemma 4.6, item 2 (resolvents).** The resolvent of the contraction is a variant of
the resolvent of `δ`. -/
theorem resolvent_variant (hδ : δ.Admissible (direct Ψ' Ψ) C) (hsol : δ.Solvable (direct Ψ' Ψ))
    (hrep : ∀ k, (rep k).Admissible Ψ A) (hreps : ∀ k, (rep k).Solvable Ψ) :
    Clause.Variant (c.contracted.resolvent (Staging.staged Ψ' Ψ rep))
      (δ.resolvent (direct Ψ' Ψ)) :=
  (variant_resolvent_expand (c.exists_item_contracted hδ) hreps
    (fun k _ hu => (hrep k).inst_lt_of_mem_endpoints hu)
    (c.solvable hδ hsol hrep hreps)).symm.trans
    ((c.iso hδ hrep).resolvent_variant (direct Ψ' Ψ)).symm

end Contraction

end Contraction

end Staging

end TranscendentalSyntax
