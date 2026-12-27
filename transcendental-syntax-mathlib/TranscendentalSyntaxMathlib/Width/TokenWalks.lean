import TranscendentalSyntaxMathlib.Width.TokenGraph

/-!
# Levels along the walks of the token graph

Theorem 7.35 ("Doubling machines") of Paper IV (Resources) at main 53df42cb, Section 7.10
("Slots and doubling"), in part, for a doubling machine `P` without halving slots: (d) ⟺ (e) of
(1), and the value and the bounds of `L` in (2). The token graph `G(P)` is in
`Width/TokenGraph.lean`.

* **Levels along walks** (`DoublingMachine.le_letterLevels`,
  `DoublingMachine.le_wordLevels_of_walk`, `DoublingMachine.exists_walk_of_level`): the edges of
  `G(P)` follow a token through a word. A walk from `(Ω, s)` to `(Ω', j)` with the weight `c`
  lifts any `k` whose tokens are `Ω` to a vector `T_w(k)` with `T_w(k)_j ≥ k_s + c` and the tokens
  `Ω'`; and each level `T_w(0)_j ≥ 1` is `1` plus the weight of a walk to `(Φ_w(∅), j)`, by
  induction on `w`, following the slot of the largest `k_s - pr_s` in the piece of `v_j`.
* **Components** (`TokenReach`, `NoHeavyCycle`, `tokenVertices`, `tokenComponent`,
  `componentCount`, `reachedComponents`): (e) reads "no edge of weight `1` from a vertex `x` leads
  to a vertex from which a walk leads back to `x`", which is "every closed walk has the weight
  `0`" (`noHeavyCycle_iff`). Under (e), the number of the strongly connected components that a
  vertex reaches does not grow along an edge and drops along an edge of weight `1`, so a walk
  weighs less than the number of the components (`TokenWalk.weight_lt`), which is at most
  `n 2^n` for `n = 2^r` (`componentCount_le`).
* **(d) ⟺ (e)** (`DoublingMachine.bddAbove_levels_iff`): a closed walk of positive weight,
  repeated, gives unbounded levels; under (e), each level is at most the number of the
  components.
* **The value and the bounds of `L`** (`DoublingMachine.largestLevel_eq_zero`,
  `DoublingMachine.largestLevel_eq`, `DoublingMachine.largestLevel_le`): when the levels are
  bounded, `L = 0` if `G(P)` has no vertex, and otherwise `L` is `1` plus the largest weight of a
  walk of `G(P)`; and `L` is at most the number of the strongly connected components of `G(P)`,
  at most `n 2^n`.

Uses, from the core: `Term`. From this package: `Width/MachineFlows.lean` (`DoublingMachine`,
`DoublingMachine.NoHalving`, `bar`, `bar_bar`, `bar_lt`, `pairBit`, `slotAt`, `slotVar`),
`Width/MachineLevels.lean` (`InPiece`, `mem_pieceSlots`, `pieceLevel`, `flowLevels`,
`swapLevels`, `letterLevels`, `letterLevels_self`, `letterLevels_of_ne`, `wordLevels`, `levels`,
`largestLevel`, `wordLevels_concat`) and
`Width/TokenGraph.lean`. From Mathlib: `Finset.card_le_card`, `Finset.card_lt_card`,
`Finset.card_pos`, `Finset.card_product`, `Finset.card_powerset`, `Nat.sSup_mem`, `le_csSup`,
`csSup_le` and `List.reverseRecOn`.
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax

universe u v
variable {Symbol : Type u} {ι : Type v} [DecidableEq ι]

/-! ## Levels along walks -/

section Levels

variable {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw : ι}

/-- **An edge lifts a level by its weight**: along an edge from `(Ω, s)` to `(Ω', j)` with the
letter `i` and the weight `c`, if `Ω` is the set of the tokens of `k` and `s ∈ Ω`, then
`T_i(k)_j ≥ k_s + c`, and `Ω'` is the set of the tokens of `T_i(k)`. -/
theorem DoublingMachine.le_letterLevels (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) {i : ι} {x y : Finset Nat × Nat} {c : Nat}
    (he : TokenEdge r E sw i x y c) {k : Nat → Nat} (hk : tokens r k = x.1) (hs : x.2 ∈ x.1) :
    k x.2 + c ≤ letterLevels r E sw i k y.2 ∧ tokens r (letterLevels r E sw i k) = y.1 := by
  rw [← hk] at hs
  obtain ⟨hlt, hks⟩ := mem_tokens.mp hs
  rw [hP.tokens_letterLevels hH, hk]
  cases he with
  | @move i Ω s j hi hm =>
    have hle := le_pieceLevel (hm.inPiece k)
    rw [hm.pairBit_left] at hle
    refine ⟨?_, letterTokens_of_ne hi Ω⟩
    show k s + 0 ≤ letterLevels r E sw i k j
    rw [letterLevels_of_ne hi]
    unfold flowLevels
    omega
  | @piece i Ω s j hi _ _ hd hv =>
    have hk' : tokens r k = Ω := hk
    rw [← hk'] at hv
    have hle := le_pieceLevel (inPiece_tokenLevels.mp hv)
    have hb := pairBit_le_one (slotAt r (E i).1 s)
    have hks' : k s ≠ 0 := hks
    refine ⟨?_, letterTokens_of_ne hi Ω⟩
    show k s + (1 - pairBit (slotAt r (E i).1 s)) ≤ letterLevels r E sw i k j
    rw [letterLevels_of_ne hi]
    unfold flowLevels
    rw [hd]
    omega
  | @swap Ω s =>
    have hlt' : s < 2 ^ r := hlt
    refine ⟨?_, letterTokens_self Ω⟩
    show k s + 0 ≤ letterLevels r E sw sw k (bar r s)
    rw [letterLevels_self]
    show k s + 0 ≤ k (bar r (bar r s))
    rw [bar_bar hP.one_le hlt']
    exact Nat.le_of_eq (Nat.add_zero _)

/-- **A walk lifts a level by its weight**: along a walk from `(Ω, s)` to `(Ω', j)` that spells
`w`, with the weight `c`, if `Ω` is the set of the tokens of `k`, then `T_w(k)_j ≥ k_s + c`, and
`Ω'` is the set of the tokens of `T_w(k)`. -/
theorem DoublingMachine.le_wordLevels_of_walk (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) {w : List ι} {x y : Finset Nat × Nat} {c : Nat}
    (h : TokenWalk r E sw w x y c) {k : Nat → Nat} (hk : tokens r k = x.1) :
    k x.2 + c ≤ wordLevels r E sw w k y.2 ∧ tokens r (wordLevels r E sw w k) = y.1 := by
  induction h generalizing k with
  | nil _ => exact ⟨Nat.le_of_eq (Nat.add_zero _), hk⟩
  | cons hx he _ ih =>
    obtain ⟨h1, h2⟩ := hP.le_letterLevels hH he hk hx.1
    obtain ⟨h3, h4⟩ := ih h2
    exact ⟨le_trans (by omega) h3, h4⟩

/-- **Each positive level, less `1`, is the weight of a walk**: if `T_w(0)_j ≥ 1`, then a walk of
`G(P)` with some weight `c` ends at `(Φ_w(∅), j)`, and `T_w(0)_j = c + 1`. -/
theorem DoublingMachine.exists_walk_of_level (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (w : List ι) :
    ∀ j, j < 2 ^ r → wordLevels r E sw w (fun _ => 0) j ≠ 0 →
      ∃ (u : List ι) (x : Finset Nat × Nat) (c : Nat),
        TokenWalk r E sw u x (wordTokens r E sw w ∅, j) c ∧
          wordLevels r E sw w (fun _ => 0) j = c + 1 := by
  induction w using List.reverseRecOn with
  | nil => exact fun _ _ h => absurd rfl h
  | append_singleton w i ih =>
    intro j hj hne
    have hΩ := hP.tokens_wordLevels_zero hH w
    rw [wordLevels_concat] at hne ⊢
    rw [wordTokens_append, wordTokens_singleton]
    by_cases hi : i = sw
    · rw [hi, letterLevels_self] at hne
      rw [hi, letterLevels_self, letterTokens_self]
      obtain ⟨u, x, c, hw, hc⟩ := ih (bar r j) (bar_lt r j) hne
      have he : TokenEdge r E sw sw (wordTokens r E sw w ∅, bar r j)
          (swapTokens r (wordTokens r E sw w ∅), bar r (bar r j)) 0 := .swap
      rw [bar_bar hP.one_le hj] at he
      refine ⟨u ++ [sw], x, c + 0, hw.append (.single hw.vertex_right he), ?_⟩
      unfold swapLevels
      omega
    · rw [letterLevels_of_ne hi] at hne
      rw [letterLevels_of_ne hi, letterTokens_of_ne hi]
      have hf := hP.machine i hi
      obtain ⟨v, hv | hv⟩ := hf.right j hj
      · rw [flowLevels_var hv] at hne ⊢
        obtain ⟨s, hsm, hsup⟩ := exists_mem_eq_pieceLevel hne
        have hm := hf.isMoveSlot_of_inPiece hj (hH i hi j hj) hv (mem_pieceSlots.mp hsm)
        rw [hm.pairBit_left, Nat.sub_zero] at hsup
        rw [hsup] at hne
        obtain ⟨u, x, c, hw, hc⟩ := ih s hm.1 hne
        have he : TokenEdge r E sw i (wordTokens r E sw w ∅, s)
            (flowTokens r (E i) (wordTokens r E sw w ∅), j) 0 := .move hi hm
        exact ⟨u ++ [i], x, c + 0, hw.append (.single hw.vertex_right he), by omega⟩
      · have hd : pairBit (slotAt r (E i).2 j) = 1 := by
          rw [hv]
          rfl
        by_cases ha : pieceLevel r (E i).1 (wordLevels r E sw w fun _ => 0)
            (slotVar (slotAt r (E i).2 j)) = 0
        · have hx : IsTokenVertex r E sw (flowTokens r (E i) (wordTokens r E sw w ∅), j) := by
            refine ⟨mem_flowTokens.mpr ⟨hj, Or.inl hd⟩, w ++ [i], ?_⟩
            rw [wordTokens_append, wordTokens_singleton, letterTokens_of_ne hi]
          refine ⟨[], _, 0, .nil hx, ?_⟩
          unfold flowLevels
          omega
        · obtain ⟨s, hsm, hsup⟩ := exists_mem_eq_pieceLevel ha
          have hp := mem_pieceSlots.mp hsm
          have hb := pairBit_le_one (slotAt r (E i).1 s)
          obtain ⟨u, x, c, hw, hc⟩ := ih s hp.1 (by omega)
          have hv' : InPiece r (E i).1 (tokenLevels (wordTokens r E sw w ∅))
              (slotVar (slotAt r (E i).2 j)) s := by
            rw [← hΩ]
            exact inPiece_tokenLevels.mpr hp
          have he : TokenEdge r E sw i (wordTokens r E sw w ∅, s)
              (flowTokens r (E i) (wordTokens r E sw w ∅), j)
              (1 - pairBit (slotAt r (E i).1 s)) :=
            .piece hi (hf.not_isMoveSlot hj hd hp) hj hd hv'
          refine ⟨u ++ [i], x, c + (1 - pairBit (slotAt r (E i).1 s)),
            hw.append (.single hw.vertex_right he), ?_⟩
          unfold flowLevels
          omega

end Levels

/-! ## Components -/

/-- **Reachability** in `G(P)`: a walk leads from `x` to `y`. -/
def TokenReach (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι)
    (x y : Finset Nat × Nat) : Prop :=
  ∃ (w : List ι) (c : Nat), TokenWalk r E sw w x y c

/-- **No cycle of `G(P)` has an edge of weight `1`** ((e) of Theorem 7.35(1)): no edge of
weight `1` from a vertex `x` leads to a vertex from which a walk leads back to `x`. -/
def NoHeavyCycle (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι) : Prop :=
  ∀ (i : ι) (x y : Finset Nat × Nat), IsTokenVertex r E sw x → TokenEdge r E sw i x y 1 →
    ¬ TokenReach r E sw y x

/-- **The vertices of `G(P)`**, as a finite set. -/
noncomputable def tokenVertices (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι) :
    Finset (Finset Nat × Nat) := by
  classical
  exact ((Finset.range (2 ^ r)).powerset ×ˢ Finset.range (2 ^ r)).filter (IsTokenVertex r E sw)

/-- **The strongly connected component of `x`** in `G(P)`: the vertices that `x` reaches and
that reach `x`. -/
noncomputable def tokenComponent (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι)
    (x : Finset Nat × Nat) : Finset (Finset Nat × Nat) := by
  classical
  exact (tokenVertices r E sw).filter fun y => TokenReach r E sw x y ∧ TokenReach r E sw y x

/-- **The number of the strongly connected components of `G(P)`.** -/
noncomputable def componentCount (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι) : Nat :=
  ((tokenVertices r E sw).image (tokenComponent r E sw)).card

/-- **The strongly connected components that a vertex `x` reaches.** -/
noncomputable def reachedComponents (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι)
    (x : Finset Nat × Nat) : Finset (Finset (Finset Nat × Nat)) := by
  classical
  exact ((tokenVertices r E sw).filter (TokenReach r E sw x)).image (tokenComponent r E sw)

section Components

variable {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw : ι}

/-- A vertex reaches itself. -/
theorem TokenReach.refl {x : Finset Nat × Nat} (hx : IsTokenVertex r E sw x) :
    TokenReach r E sw x x :=
  ⟨[], 0, .nil hx⟩

/-- Reachability is transitive. -/
theorem TokenReach.trans {x y z : Finset Nat × Nat} (h : TokenReach r E sw x y)
    (h' : TokenReach r E sw y z) : TokenReach r E sw x z := by
  obtain ⟨w, c, h⟩ := h
  obtain ⟨w', c', h'⟩ := h'
  exact ⟨w ++ w', c + c', h.append h'⟩

/-- What a vertex reaches is a vertex. -/
theorem TokenReach.vertex_right {x y : Finset Nat × Nat} (h : TokenReach r E sw x y) :
    IsTokenVertex r E sw y := by
  obtain ⟨_, _, h⟩ := h
  exact h.vertex_right

/-- An edge from a vertex reaches its target. -/
theorem TokenEdge.reach {i : ι} {x y : Finset Nat × Nat} {c : Nat}
    (hx : IsTokenVertex r E sw x) (he : TokenEdge r E sw i x y c) : TokenReach r E sw x y :=
  ⟨[i], c, .single hx he⟩

/-- **A walk of positive weight has an edge of weight `1`** from a vertex that it reaches to a
vertex that reaches its end. -/
theorem TokenWalk.exists_heavy {w : List ι} {x z : Finset Nat × Nat} {c : Nat}
    (h : TokenWalk r E sw w x z c) (hc : c ≠ 0) :
    ∃ (i : ι) (a b : Finset Nat × Nat), IsTokenVertex r E sw a ∧ TokenEdge r E sw i a b 1 ∧
      TokenReach r E sw x a ∧ TokenReach r E sw b z := by
  induction h with
  | nil _ => exact absurd rfl hc
  | @cons i x y z c c' w hx he hw ih =>
    by_cases h0 : c = 0
    · subst h0
      obtain ⟨i', a, b, ha, hab, hya, hbz⟩ := ih (by omega)
      exact ⟨i', a, b, ha, hab, (he.reach hx).trans hya, hbz⟩
    · have h1 : c = 1 := by
        have := he.weight_le_one
        omega
      subst h1
      exact ⟨i, x, y, hx, he, .refl hx, ⟨w, c', hw⟩⟩

/-- **(e) on closed walks**: no cycle of `G(P)` has an edge of weight `1` exactly when every
closed walk of `G(P)` has the weight `0`. -/
theorem noHeavyCycle_iff : NoHeavyCycle r E sw ↔
    ∀ (w : List ι) (x : Finset Nat × Nat) (c : Nat), TokenWalk r E sw w x x c → c = 0 := by
  constructor
  · intro hn w x c h
    by_contra hc
    obtain ⟨i, a, b, ha, hab, hxa, hbx⟩ := h.exists_heavy hc
    exact hn i a b ha hab (hbx.trans hxa)
  · rintro h i x y hx he ⟨w, c, hw⟩
    have := h (i :: w) x (1 + c) (.cons hx he hw)
    omega

/-- The vertices of `G(P)`. -/
theorem mem_tokenVertices {x : Finset Nat × Nat} :
    x ∈ tokenVertices r E sw ↔ IsTokenVertex r E sw x := by
  classical
  unfold tokenVertices
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr h.lt⟩, h⟩⟩
  obtain ⟨-, w, hw⟩ := h
  rw [Finset.mem_powerset, hw]
  exact wordTokens_subset w (Finset.empty_subset _)

/-- The component of `x` holds the vertices that `x` reaches and that reach `x`. -/
theorem mem_tokenComponent {x y : Finset Nat × Nat} :
    y ∈ tokenComponent r E sw x ↔ TokenReach r E sw x y ∧ TokenReach r E sw y x := by
  classical
  unfold tokenComponent
  rw [Finset.mem_filter, mem_tokenVertices]
  exact ⟨fun h => h.2, fun h => ⟨h.1.vertex_right, h⟩⟩

/-- The components that `x` reaches are those of the vertices that `x` reaches. -/
theorem mem_reachedComponents {x : Finset Nat × Nat} {C : Finset (Finset Nat × Nat)} :
    C ∈ reachedComponents r E sw x ↔
      ∃ y, TokenReach r E sw x y ∧ tokenComponent r E sw y = C := by
  classical
  unfold reachedComponents
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, Finset.mem_filter.mpr ⟨mem_tokenVertices.mpr hy.vertex_right, hy⟩, rfl⟩

/-- **`G(P)` has at most `n 2^n` vertices**, for `n = 2^r`: the pairs `(Ω, s)` of a set of slots
and a slot. -/
theorem card_tokenVertices_le : (tokenVertices r E sw).card ≤ 2 ^ r * 2 ^ 2 ^ r := by
  classical
  unfold tokenVertices
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_powerset, Finset.card_range]
  exact Nat.le_of_eq (Nat.mul_comm _ _)

/-- **`G(P)` has at most `n 2^n` strongly connected components**, for `n = 2^r`. -/
theorem componentCount_le : componentCount r E sw ≤ 2 ^ r * 2 ^ 2 ^ r :=
  Finset.card_image_le.trans card_tokenVertices_le

/-- Along an edge from a vertex, the reached components can only shrink. -/
theorem TokenEdge.reachedComponents_subset {i : ι} {x y : Finset Nat × Nat} {c : Nat}
    (hx : IsTokenVertex r E sw x) (he : TokenEdge r E sw i x y c) :
    reachedComponents r E sw y ⊆ reachedComponents r E sw x := fun C hC => by
  obtain ⟨z, hz, rfl⟩ := mem_reachedComponents.mp hC
  exact mem_reachedComponents.mpr ⟨z, (he.reach hx).trans hz, rfl⟩

/-- **Along an edge of weight `1`, a component is lost**, when no cycle has an edge of weight
`1`: the component of the source, which its target does not reach. -/
theorem TokenEdge.card_reachedComponents (hn : NoHeavyCycle r E sw) {i : ι}
    {x y : Finset Nat × Nat} {c : Nat} (hx : IsTokenVertex r E sw x)
    (he : TokenEdge r E sw i x y c) :
    (reachedComponents r E sw y).card + c ≤ (reachedComponents r E sw x).card := by
  have hsub := he.reachedComponents_subset hx
  have hc := he.weight_le_one
  by_cases h0 : c = 0
  · rw [h0, Nat.add_zero]
    exact Finset.card_le_card hsub
  · have h1 : c = 1 := by omega
    subst h1
    have hlt : (reachedComponents r E sw y).card < (reachedComponents r E sw x).card := by
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
        ⟨tokenComponent r E sw x, mem_reachedComponents.mpr ⟨x, .refl hx, rfl⟩, ?_⟩)
      intro hmem
      obtain ⟨z, hyz, hzx⟩ := mem_reachedComponents.mp hmem
      have hx' : x ∈ tokenComponent r E sw z := by
        rw [hzx]
        exact mem_tokenComponent.mpr ⟨.refl hx, .refl hx⟩
      exact hn i x y hx he (hyz.trans (mem_tokenComponent.mp hx').1)
    omega

/-- Along a walk, the reached components drop by at least its weight, when no cycle has an edge
of weight `1`. -/
theorem TokenWalk.card_reachedComponents (hn : NoHeavyCycle r E sw) {w : List ι}
    {x z : Finset Nat × Nat} {c : Nat} (h : TokenWalk r E sw w x z c) :
    (reachedComponents r E sw z).card + c ≤ (reachedComponents r E sw x).card := by
  induction h with
  | nil _ => exact Nat.le_of_eq (Nat.add_zero _)
  | cons hx he _ ih =>
    have := he.card_reachedComponents hn hx
    omega

/-- **A walk weighs less than the number of the strongly connected components of `G(P)`**,
when no cycle has an edge of weight `1`. -/
theorem TokenWalk.weight_lt (hn : NoHeavyCycle r E sw) {w : List ι} {x z : Finset Nat × Nat}
    {c : Nat} (h : TokenWalk r E sw w x z c) : c < componentCount r E sw := by
  have h1 := h.card_reachedComponents hn
  have h2 : (reachedComponents r E sw x).card ≤ componentCount r E sw := by
    refine Finset.card_le_card fun C hC => ?_
    obtain ⟨y, hxy, rfl⟩ := mem_reachedComponents.mp hC
    exact Finset.mem_image_of_mem _ (mem_tokenVertices.mpr hxy.vertex_right)
  have h3 : 0 < (reachedComponents r E sw z).card :=
    Finset.card_pos.mpr
      ⟨tokenComponent r E sw z, mem_reachedComponents.mpr ⟨z, .refl h.vertex_right, rfl⟩⟩
  omega

end Components

/-! ## Theorem 7.35: (d) ⟺ (e), and `L` -/

section Levels

variable {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw : ι}

/-- **The levels are at most the number of the strongly connected components of `G(P)`**, when
no cycle has an edge of weight `1`. -/
theorem DoublingMachine.wordLevels_le_componentCount (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (hn : NoHeavyCycle r E sw) (w : List ι) {j : Nat}
    (hj : j < 2 ^ r) : wordLevels r E sw w (fun _ => 0) j ≤ componentCount r E sw := by
  by_cases h0 : wordLevels r E sw w (fun _ => 0) j = 0
  · rw [h0]
    exact Nat.zero_le _
  · obtain ⟨_, _, c, hw, hc⟩ := hP.exists_walk_of_level hH w j hj h0
    have := hw.weight_lt hn
    omega

/-- **Theorem 7.35(1), (d) ⟺ (e)**: the levels of a doubling machine without halving slots are
bounded exactly when no cycle of its token graph has an edge of weight `1`. -/
theorem DoublingMachine.bddAbove_levels_iff (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) :
    BddAbove (levels r E sw) ↔ NoHeavyCycle r E sw := by
  constructor
  · rintro ⟨B, hB⟩
    rw [noHeavyCycle_iff]
    intro w x c h
    by_contra hc
    obtain ⟨w', hw'⟩ := h.iterate (B + 1)
    obtain ⟨-, w0, hw0⟩ := h.vertex_left
    have hk : tokens r (wordLevels r E sw w0 fun _ => 0) = x.1 := by
      rw [hP.tokens_wordLevels_zero hH, hw0]
    obtain ⟨h1, -⟩ := hP.le_wordLevels_of_walk hH hw' hk
    have h2 := hB ⟨w0 ++ w', x.2, h.vertex_left.lt, rfl⟩
    rw [wordLevels_append] at h2
    have h3 : B + 1 ≤ (B + 1) * c := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hc)
    generalize (B + 1) * c = m at h1 h3
    omega
  · intro hn
    refine ⟨componentCount r E sw, ?_⟩
    rintro _ ⟨w, j, hj, rfl⟩
    exact hP.wordLevels_le_componentCount hH hn w hj

/-- `0` is a level: the empty word has `T(0) = 0`. -/
theorem zero_mem_levels : 0 ∈ levels r E sw :=
  ⟨[], 0, Nat.two_pow_pos r, rfl⟩

/-- **`L` is the largest level**, when the levels are bounded. -/
theorem isGreatest_largestLevel (h : BddAbove (levels r E sw)) :
    IsGreatest (levels r E sw) (largestLevel r E sw) :=
  ⟨Nat.sSup_mem ⟨0, zero_mem_levels⟩ h, fun _ ha => le_csSup h ha⟩

/-- **Theorem 7.35(2), without vertices**: `L = 0` when `G(P)` has no vertex. -/
theorem DoublingMachine.largestLevel_eq_zero (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (h : ∀ x, ¬ IsTokenVertex r E sw x) :
    largestLevel r E sw = 0 := by
  have hl : ∀ ℓ ∈ levels r E sw, ℓ ≤ 0 := by
    rintro _ ⟨w, s, hs, rfl⟩
    refine Nat.le_of_eq (Classical.byContradiction fun hne => h (wordTokens r E sw w ∅, s) ?_)
    refine ⟨?_, w, rfl⟩
    show s ∈ wordTokens r E sw w ∅
    rw [← hP.tokens_wordLevels_zero hH w]
    exact mem_tokens.mpr ⟨hs, hne⟩
  exact Nat.le_zero.mp (csSup_le ⟨0, zero_mem_levels⟩ hl)

/-- **Theorem 7.35(2), the value of `L`**: when the levels are bounded and `G(P)` has a vertex,
`L` is `1` plus the largest weight of a walk of `G(P)`. -/
theorem DoublingMachine.largestLevel_eq (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (hb : BddAbove (levels r E sw))
    (h : ∃ x, IsTokenVertex r E sw x) :
    ∃ c, IsGreatest {c | ∃ (w : List ι) (x y : Finset Nat × Nat), TokenWalk r E sw w x y c} c ∧
      largestLevel r E sw = c + 1 := by
  obtain ⟨hL, hLub⟩ := isGreatest_largestLevel hb
  have hwalk : ∀ (w : List ι) (x y : Finset Nat × Nat) (c : Nat), TokenWalk r E sw w x y c →
      c + 1 ≤ largestLevel r E sw := by
    intro w x y c hw
    obtain ⟨hs, w0, hw0⟩ := hw.vertex_left
    have hk : tokens r (wordLevels r E sw w0 fun _ => 0) = x.1 := by
      rw [hP.tokens_wordLevels_zero hH, hw0]
    obtain ⟨h1, -⟩ := hP.le_wordLevels_of_walk hH hw hk
    rw [← hk] at hs
    have hx := (mem_tokens.mp hs).2
    have h2 := hLub ⟨w0 ++ w, y.2, hw.vertex_right.lt, rfl⟩
    rw [wordLevels_append] at h2
    omega
  obtain ⟨x, hx⟩ := h
  have hpos : largestLevel r E sw ≠ 0 := by
    have := hwalk [] x x 0 (.nil hx)
    omega
  obtain ⟨w, s, hs, hws⟩ := hL
  rw [← hws] at hpos
  obtain ⟨u, x', c, hw, hc⟩ := hP.exists_walk_of_level hH w s hs hpos
  refine ⟨c, ⟨⟨u, x', _, hw⟩, ?_⟩, by rw [← hws, hc]⟩
  rintro c' ⟨w', a, b, hw'⟩
  have := hwalk w' a b c' hw'
  rw [← hws, hc] at this
  omega

/-- **Theorem 7.35(2), the bounds of `L`**: when the levels are bounded, `L` is at most the
number of the strongly connected components of `G(P)`, which is at most `n 2^n` for
`n = 2^r`. -/
theorem DoublingMachine.largestLevel_le (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (hb : BddAbove (levels r E sw)) :
    largestLevel r E sw ≤ componentCount r E sw ∧ componentCount r E sw ≤ 2 ^ r * 2 ^ 2 ^ r := by
  refine ⟨?_, componentCount_le⟩
  obtain ⟨w, s, hs, hws⟩ := (isGreatest_largestLevel hb).1
  rw [← hws]
  exact hP.wordLevels_le_componentCount hH ((hP.bddAbove_levels_iff hH).mp hb) w hs

end Levels

end GradedFlows
end Contraction
