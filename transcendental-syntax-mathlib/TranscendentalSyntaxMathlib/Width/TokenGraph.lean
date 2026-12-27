import TranscendentalSyntaxMathlib.Width.MachineLevels

/-!
# The token graph of a doubling machine

The token graph `G(P)` of a doubling machine `P` without halving slots, defined in Paper IV
(Resources) at main 53df42cb, Section 7.10 ("Slots and doubling"), before Theorem 7.35
("Doubling machines"), and its walks. The levels along the walks, (d) ⟺ (e) of Theorem 7.35(1)
and the value and the bounds of `L` in Theorem 7.35(2) are in `Width/TokenWalks.lean`.

* **Tokens** (`tokens`, `IsMoveSlot`, `flowTokens`, `swapTokens`, `letterTokens`,
  `wordTokens`). The tokens of a vector `k` are its slots `s` with `k_s ≥ 1`. In a flow
  `f = [b⁻(t), b⁺(t')]`, a whole slot of `t` whose variable is also a slot of `t'`, its target,
  is a move slot; the other slots of `t` are piece slots. `Φ_f(Ω)` is the set of the doubles of
  `t'` and of the targets of the move slots in `Ω`, `Φ_S(Ω) = {s̄ : s ∈ Ω}`, and `Φ_w` applies
  the maps of the letters of `w` in turn.
* **The tokens of the levels** (`MachineFlow.tokens_flowLevels`, `tokens_swapLevels`,
  `DoublingMachine.tokens_wordLevels_zero`): without halving slots, the tokens of `T_f(k)` are
  `Φ_f` of those of `k`, so the slots `s` with `T_w(0)_s ≥ 1` form the set `Φ_w(∅)`, which the
  paper reads off Lemma "Levels". The slots of `t` with the variable of a slot of `t'` that is not
  halving are whole slots (`MachineFlow.slot_eq_var`), so the piece of that variable holds only
  move slots with that target (`MachineFlow.isMoveSlot_of_inPiece`); and a slot in the piece of
  the variable of a double is a piece slot (`MachineFlow.not_isMoveSlot`).
* **The token graph** (`IsTokenVertex`, `TokenEdge`, `TokenWalk`): its vertices are the pairs
  `(Ω, s)` with `s ∈ Ω` and `Ω = Φ_w(∅)` for a word `w`. From `(Ω, s)`, each flow `f` other than
  the swap gives an edge of weight `0` to `(Φ_f(Ω), j)` when `s` is a move slot of `f` with the
  target `j`, and an edge of weight `1 - pr_s` to `(Φ_f(Ω), j)` when `s` is a piece slot of `f`
  whose piece at `Ω` holds the variable of the double at the slot `j` of `t'`; the swap gives an
  edge of weight `0` to `(Φ_S(Ω), s̄)`. Edges carry their letters; the edges of `G(P)` are those
  from its vertices, which lead to vertices (`TokenEdge.vertex`), and its walks (`TokenWalk`)
  start at vertices and carry the words that they spell and their weights.

Uses, from the core: `Term`, `Term.Absent`. From this package: `Width/MachineFlows.lean`
(`MachineFlow`, `DoublingMachine`, `DoublingMachine.NoHalving`, `Halving`, `slotAt`, `pairBit`,
`slotVar`, `bar`, `bar_bar`, `bar_lt`, `SlotJoined`, `SlotLinked`) and `Width/MachineLevels.lean`
(`KeptSlot`, `InPiece`, `SlotJoined.mono`, `pieceSlots`, `mem_pieceSlots`, `pieceLevel`,
`flowLevels`, `swapLevels`, `letterLevels`, `letterLevels_self`, `letterLevels_of_ne`,
`wordLevels`). From Mathlib: `Finset.sup`, `Finset.le_sup`, `Finset.exists_mem_eq_sup`,
`Relation.EqvGen.mono`.
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## Tokens -/

/-- **The tokens of a vector `k`**: its slots `s < 2^r` with `k_s ≥ 1`. -/
def tokens (r : Nat) (k : Nat → Nat) : Finset Nat :=
  (Finset.range (2 ^ r)).filter fun s => k s ≠ 0

/-- The tokens of a vector are its slots with a positive entry. -/
theorem mem_tokens {r : Nat} {k : Nat → Nat} {s : Nat} :
    s ∈ tokens r k ↔ s < 2 ^ r ∧ k s ≠ 0 := by
  rw [tokens, Finset.mem_filter, Finset.mem_range]

/-- The zero vector has no token. -/
theorem tokens_zero (r : Nat) : tokens r (fun _ => 0) = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ h => (mem_tokens.mp h).2 rfl

/-- **The vector of a set `Ω` of tokens**: `1` at the slots of `Ω` and `0` elsewhere. -/
def tokenLevels (Ω : Finset Nat) (s : Nat) : Nat :=
  if s ∈ Ω then 1 else 0

/-- A slot is kept at the vector of the tokens of `k` exactly when it is kept at `k`. -/
theorem keptSlot_tokenLevels {r : Nat} {t : Term Symbol} {k : Nat → Nat} {s : Nat}
    (hs : s < 2 ^ r) : KeptSlot r t (tokenLevels (tokens r k)) s ↔ KeptSlot r t k s := by
  have h : tokenLevels (tokens r k) s ≠ 0 ↔ k s ≠ 0 := by
    by_cases hk : k s = 0
    · have hm : s ∉ tokens r k := fun hm => (mem_tokens.mp hm).2 hk
      simp [tokenLevels, hm, hk]
    · have hm : s ∈ tokens r k := mem_tokens.mpr ⟨hs, hk⟩
      simp [tokenLevels, hm, hk]
  unfold KeptSlot
  rw [h]

/-- A component of the graph on a set of slots lies in one of the graph on a set with at least
its slots below `2^r`. -/
theorem SlotJoined.mono_lt {r : Nat} {t : Term Symbol} {A B : Nat → Prop}
    (hAB : ∀ s, s < 2 ^ r → A s → B s) {x x' : Nat} (h : SlotJoined r t A x x') :
    SlotJoined r t B x x' :=
  Relation.EqvGen.mono (fun _ _ ⟨s, hs, hA, ha, hb⟩ => ⟨s, hs, hAB s hs hA, ha, hb⟩) _ _ h

/-- **The piece of `v` at `k` depends only on the slots kept at `k`.** -/
theorem inPiece_congr {r : Nat} {t : Term Symbol} {k k' : Nat → Nat}
    (h : ∀ s, s < 2 ^ r → (KeptSlot r t k s ↔ KeptSlot r t k' s)) {v s : Nat} :
    InPiece r t k v s ↔ InPiece r t k' v s := by
  constructor
  · rintro ⟨hs, hk, x, hx, hxv⟩
    exact ⟨hs, (h s hs).mp hk, x, hx, SlotJoined.mono_lt (fun s hs => (h s hs).mp) hxv⟩
  · rintro ⟨hs, hk, x, hx, hxv⟩
    exact ⟨hs, (h s hs).mpr hk, x, hx, SlotJoined.mono_lt (fun s hs => (h s hs).mpr) hxv⟩

/-- The piece of `v` at `k` is the piece of `v` at the vector of the tokens of `k`. -/
theorem inPiece_tokenLevels {r : Nat} {t : Term Symbol} {k : Nat → Nat} {v s : Nat} :
    InPiece r t (tokenLevels (tokens r k)) v s ↔ InPiece r t k v s :=
  inPiece_congr fun _ hs => keptSlot_tokenLevels hs

/-- `pr_s` and `dbl_j` are `0` or `1`. -/
theorem pairBit_le_one : ∀ a : Term Symbol, pairBit a ≤ 1
  | .pair _ _ => Nat.le_refl 1
  | .var _ => Nat.zero_le 1
  | .symbol _ => Nat.zero_le 1

/-- A positive `a_k(v)` is `k_s - pr_s` at a slot `s` of the piece of `v`. -/
theorem exists_mem_eq_pieceLevel {r : Nat} {t : Term Symbol} {k : Nat → Nat} {v : Nat}
    (h : pieceLevel r t k v ≠ 0) :
    ∃ s ∈ pieceSlots r t k v, pieceLevel r t k v = k s - pairBit (slotAt r t s) := by
  have hne : (pieceSlots r t k v).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro he
    apply h
    unfold pieceLevel
    rw [he, Finset.sup_empty]
    rfl
  exact Finset.exists_mem_eq_sup _ hne _

/-- `k_s - pr_s ≤ a_k(v)` for a slot `s` of the piece of `v`. -/
theorem le_pieceLevel {r : Nat} {t : Term Symbol} {k : Nat → Nat} {v s : Nat}
    (h : InPiece r t k v s) : k s - pairBit (slotAt r t s) ≤ pieceLevel r t k v :=
  Finset.le_sup (f := fun s => k s - pairBit (slotAt r t s)) (mem_pieceSlots.mpr h)

/-! ## Move slots and the tokens of a flow -/

/-- **A move slot** `s` of a flow `f = [b⁻(t), b⁺(t')]`, with the **target** `j`: a whole slot of
`t` whose variable is the slot `j` of `t'`. The other slots of `t` are its piece slots. -/
def IsMoveSlot (r : Nat) (f : Term Symbol × Term Symbol) (s j : Nat) : Prop :=
  s < 2 ^ r ∧ j < 2 ^ r ∧ ∃ v, slotAt r f.1 s = .var v ∧ slotAt r f.2 j = .var v

/-- **`Φ_f(Ω)`**, for a flow `f = [b⁻(t), b⁺(t')]`: the doubles of `t'` and the targets of the
move slots in `Ω`. -/
noncomputable def flowTokens (r : Nat) (f : Term Symbol × Term Symbol) (Ω : Finset Nat) :
    Finset Nat := by
  classical
  exact (Finset.range (2 ^ r)).filter fun j =>
    pairBit (slotAt r f.2 j) = 1 ∨ ∃ s ∈ Ω, IsMoveSlot r f s j

/-- The slots of `Φ_f(Ω)`. -/
theorem mem_flowTokens {r : Nat} {f : Term Symbol × Term Symbol} {Ω : Finset Nat} {j : Nat} :
    j ∈ flowTokens r f Ω ↔
      j < 2 ^ r ∧ (pairBit (slotAt r f.2 j) = 1 ∨ ∃ s ∈ Ω, IsMoveSlot r f s j) := by
  classical
  unfold flowTokens
  rw [Finset.mem_filter, Finset.mem_range]

/-- **`Φ_S(Ω)`**: the slots `s̄` for `s ∈ Ω`. -/
def swapTokens (r : Nat) (Ω : Finset Nat) : Finset Nat :=
  Ω.image (bar r)

section Flow

variable {r : Nat} {f : Term Symbol × Term Symbol}

/-- A move slot is a whole slot. -/
theorem IsMoveSlot.pairBit_left {s j : Nat} (hm : IsMoveSlot r f s j) :
    pairBit (slotAt r f.1 s) = 0 := by
  obtain ⟨-, -, v, h1, -⟩ := hm
  rw [h1]
  rfl

/-- **A move slot lies in the piece of the variable of its target**, at every vector. -/
theorem IsMoveSlot.inPiece {s j : Nat} (hm : IsMoveSlot r f s j) (k : Nat → Nat) :
    InPiece r f.1 k (slotVar (slotAt r f.2 j)) s := by
  obtain ⟨hs, -, v, h1, h2⟩ := hm
  rw [h2]
  refine ⟨hs, Or.inl ?_, v, ?_, Relation.EqvGen.refl _⟩
  · rw [h1]
    rfl
  · rw [h1]
    exact fun h => h rfl

/-- `T_f(k)_j` at a slot `j` of `t'` that holds a variable `v`: `a_k(v)`. -/
theorem flowLevels_var {k : Nat → Nat} {j v : Nat} (hv : slotAt r f.2 j = .var v) :
    flowLevels r f k j = pieceLevel r f.1 k v := by
  unfold flowLevels
  rw [hv]
  exact Nat.zero_add _

/-- `T_f(k)_j` at a slot `j` of `t'` that holds a double `(v, v)`: `1 + a_k(v)`. -/
theorem flowLevels_double {k : Nat → Nat} {j v : Nat}
    (hv : slotAt r f.2 j = .pair (.var v) (.var v)) :
    flowLevels r f k j = 1 + pieceLevel r f.1 k v := by
  unfold flowLevels
  rw [hv]
  rfl

/-- In a machine flow, a slot of `t` in which the variable `v` of a slot `j` of `t'` occurs is the
whole slot `v`, when `j` is not halving. -/
theorem MachineFlow.slot_eq_var (hf : MachineFlow r f) {j v s : Nat} (hh : ¬ Halving r f j)
    (hv : slotAt r f.2 j = .var v) (hs : s < 2 ^ r) (hx : ¬ Term.Absent v (slotAt r f.1 s)) :
    slotAt r f.1 s = .var v := by
  rcases hf.left s hs with ⟨y, hy⟩ | ⟨y, y', hy⟩
  · rw [hy] at hx ⊢
    have e : y = v := Classical.byContradiction hx
    rw [e]
  · exact (hh ⟨v, hv, s, hs, by rw [hy]; rfl, hx⟩).elim

/-- In a machine flow, only `v` is joined to the variable `v` of a slot `j` of `t'` that is not
halving, on any set of slots. -/
theorem MachineFlow.eq_of_slotJoined (hf : MachineFlow r f) {j v : Nat} (hh : ¬ Halving r f j)
    (hv : slotAt r f.2 j = .var v) {A : Nat → Prop} {x : Nat} (h : SlotJoined r f.1 A x v) :
    x = v := by
  have hvar : ∀ s y, s < 2 ^ r → ¬ Term.Absent v (slotAt r f.1 s) →
      ¬ Term.Absent y (slotAt r f.1 s) → y = v := by
    intro s y hs hv' hy
    rw [hf.slot_eq_var hh hv hs hv'] at hy
    have e : v = y := Classical.byContradiction hy
    exact e.symm
  have key : ∀ a b, Relation.EqvGen (SlotLinked r f.1 A) a b → (a = v ↔ b = v) := by
    intro a b hab
    induction hab with
    | rel a b hl =>
      obtain ⟨s, hs, -, ha, hb⟩ := hl
      exact ⟨fun e => hvar s b hs (e ▸ ha) hb, fun e => hvar s a hs (e ▸ hb) ha⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key x v h).mpr rfl

/-- **The piece of the variable of a slot `j` of `t'` that is not halving holds only move slots
with the target `j`.** -/
theorem MachineFlow.isMoveSlot_of_inPiece (hf : MachineFlow r f) {j v : Nat} (hj : j < 2 ^ r)
    (hh : ¬ Halving r f j) (hv : slotAt r f.2 j = .var v) {k : Nat → Nat} {s : Nat}
    (hp : InPiece r f.1 k v s) : IsMoveSlot r f s j := by
  obtain ⟨hs, -, x, hx, hxv⟩ := hp
  have e := hf.eq_of_slotJoined hh hv hxv
  rw [e] at hx
  exact ⟨hs, hj, v, hf.slot_eq_var hh hv hs hx, hv⟩

/-- **A slot in the piece of the variable of a double is a piece slot**: as the variables of
different slots of `t'` lie in different components, it is the move slot of no target. -/
theorem MachineFlow.not_isMoveSlot (hf : MachineFlow r f) {j : Nat} (hj : j < 2 ^ r)
    (hd : pairBit (slotAt r f.2 j) = 1) {k : Nat → Nat} {s : Nat}
    (hp : InPiece r f.1 k (slotVar (slotAt r f.2 j)) s) (j' : Nat) : ¬ IsMoveSlot r f s j' := by
  intro hm
  obtain ⟨-, hj', v, h1, h2⟩ := hm
  obtain ⟨-, -, x, hx, hxv⟩ := hp
  rw [h1] at hx
  have e : v = x := Classical.byContradiction hx
  subst e
  have h0 : pairBit (slotAt r f.2 j') = 0 := by
    rw [h2]
    rfl
  have hne : j' ≠ j := by
    rintro rfl
    omega
  refine hf.apart j' j hj' hj hne ?_
  rw [h2]
  exact SlotJoined.mono (fun _ _ => trivial) hxv

/-- **The tokens of `T_f(k)` are `Φ_f` of the tokens of `k`**, for a machine flow without halving
slots. -/
theorem MachineFlow.tokens_flowLevels (hf : MachineFlow r f)
    (hh : ∀ j, j < 2 ^ r → ¬ Halving r f j) (k : Nat → Nat) :
    tokens r (flowLevels r f k) = flowTokens r f (tokens r k) := by
  ext j
  rw [mem_tokens, mem_flowTokens]
  refine and_congr_right fun hj => ?_
  obtain ⟨v, hv | hv⟩ := hf.right j hj
  · have h0 : pairBit (slotAt r f.2 j) = 0 := by
      rw [hv]
      rfl
    rw [flowLevels_var hv, h0]
    constructor
    · intro hne
      obtain ⟨s, hsm, hsup⟩ := exists_mem_eq_pieceLevel hne
      have hm := hf.isMoveSlot_of_inPiece hj (hh j hj) hv (mem_pieceSlots.mp hsm)
      rw [hm.pairBit_left] at hsup
      exact Or.inr ⟨s, mem_tokens.mpr ⟨hm.1, by omega⟩, hm⟩
    · rintro (h | ⟨s, hs, hm⟩)
      · exact absurd h (by decide)
      · have hp : InPiece r f.1 k v s := by
          have h' := hm.inPiece k
          rwa [hv] at h'
        have hle := le_pieceLevel hp
        rw [hm.pairBit_left] at hle
        have hks := (mem_tokens.mp hs).2
        omega
  · have h1 : pairBit (slotAt r f.2 j) = 1 := by
      rw [hv]
      rfl
    rw [flowLevels_double hv, h1]
    exact ⟨fun _ => Or.inl rfl, fun _ => by omega⟩

end Flow

/-- **The tokens of `T_S(k)` are `Φ_S` of the tokens of `k`.** -/
theorem tokens_swapLevels {r : Nat} (hr : 1 ≤ r) (k : Nat → Nat) :
    tokens r (swapLevels r k) = swapTokens r (tokens r k) := by
  ext j
  rw [mem_tokens, swapTokens, Finset.mem_image]
  constructor
  · rintro ⟨hj, hne⟩
    exact ⟨bar r j, mem_tokens.mpr ⟨bar_lt r j, hne⟩, bar_bar hr hj⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hs, hne⟩ := mem_tokens.mp hs
    refine ⟨bar_lt r s, ?_⟩
    show k (bar r (bar r s)) ≠ 0
    rw [bar_bar hr hs]
    exact hne

/-- `Φ_f(Ω)` is a set of slots. -/
theorem flowTokens_subset (r : Nat) (f : Term Symbol × Term Symbol) (Ω : Finset Nat) :
    flowTokens r f Ω ⊆ Finset.range (2 ^ r) := fun _ hj =>
  Finset.mem_range.mpr (mem_flowTokens.mp hj).1

/-- `Φ_S(Ω)` is a set of slots. -/
theorem swapTokens_subset (r : Nat) (Ω : Finset Nat) : swapTokens r Ω ⊆ Finset.range (2 ^ r) :=
  fun _ hj => by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (bar_lt r s)

/-! ## The token graph -/

/-- **The edges of the token graph `G(P)`**, with their letters and weights. From `(Ω, s)`, a flow
`E i` other than the swap gives an edge of weight `0` to `(Φ_{E i}(Ω), j)` when `s` is a move
slot with the target `j`, and an edge of weight `1 - pr_s` to `(Φ_{E i}(Ω), j)` when `s` is a
piece slot whose piece at `Ω`, the set of the slots joined to `s` once the pair slots outside `Ω`
are taken out, holds the variable of the double at the slot `j` of `t'`; the swap gives an edge of
weight `0` to `(Φ_S(Ω), s̄)`. The edges of `G(P)` are those from its vertices (`TokenWalk`). -/
inductive TokenEdge (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι) :
    ι → Finset Nat × Nat → Finset Nat × Nat → Nat → Prop
  /-- A move slot `s` with the target `j`: an edge of weight `0`. -/
  | move {i : ι} {Ω : Finset Nat} {s j : Nat} (hi : i ≠ sw) (hm : IsMoveSlot r (E i) s j) :
      TokenEdge r E sw i (Ω, s) (flowTokens r (E i) Ω, j) 0
  /-- A piece slot `s` whose piece at `Ω` holds the variable of the double at the slot `j`: an
  edge of weight `1 - pr_s`. -/
  | piece {i : ι} {Ω : Finset Nat} {s j : Nat} (hi : i ≠ sw)
      (hp : ∀ j', ¬ IsMoveSlot r (E i) s j') (hj : j < 2 ^ r)
      (hd : pairBit (slotAt r (E i).2 j) = 1)
      (hv : InPiece r (E i).1 (tokenLevels Ω) (slotVar (slotAt r (E i).2 j)) s) :
      TokenEdge r E sw i (Ω, s) (flowTokens r (E i) Ω, j) (1 - pairBit (slotAt r (E i).1 s))
  /-- The swap: an edge of weight `0` to `(Φ_S(Ω), s̄)`. -/
  | swap {Ω : Finset Nat} {s : Nat} : TokenEdge r E sw sw (Ω, s) (swapTokens r Ω, bar r s) 0

/-- **The weights of the edges are `0` and `1`.** -/
theorem TokenEdge.weight_le_one {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw i : ι}
    {x y : Finset Nat × Nat} {c : Nat} (he : TokenEdge r E sw i x y c) : c ≤ 1 := by
  cases he with
  | move => exact Nat.zero_le 1
  | piece => exact Nat.sub_le 1 _
  | swap => exact Nat.zero_le 1

section Words

variable [DecidableEq ι]

/-- **The map of the letter `i` on tokens**: `Φ_S` for the swap index `sw`, and `Φ_{E i}` for the
other letters. -/
noncomputable def letterTokens (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw i : ι)
    (Ω : Finset Nat) : Finset Nat :=
  if i = sw then swapTokens r Ω else flowTokens r (E i) Ω

/-- **`Φ_w`**: the maps of the letters of the word `w` applied in turn. -/
noncomputable def wordTokens (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι)
    (w : List ι) (Ω : Finset Nat) : Finset Nat :=
  w.foldl (fun Ω i => letterTokens r E sw i Ω) Ω

/-- **A vertex of the token graph `G(P)`**: a pair `(Ω, s)` with `s ∈ Ω` and `Ω = Φ_w(∅)` for
some word `w`. -/
def IsTokenVertex (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι)
    (x : Finset Nat × Nat) : Prop :=
  x.2 ∈ x.1 ∧ ∃ w : List ι, x.1 = wordTokens r E sw w ∅

/-- **The walks of `G(P)`**, with the words that they spell and their weights: a walk starts at
a vertex and follows edges from vertices; its weight is the sum of those of its edges. -/
inductive TokenWalk (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι) :
    List ι → Finset Nat × Nat → Finset Nat × Nat → Nat → Prop
  /-- The empty walk at a vertex. -/
  | nil {x : Finset Nat × Nat} (hx : IsTokenVertex r E sw x) : TokenWalk r E sw [] x x 0
  /-- An edge from a vertex, followed by a walk. -/
  | cons {i : ι} {x y z : Finset Nat × Nat} {c c' : Nat} {w : List ι}
      (hx : IsTokenVertex r E sw x) (he : TokenEdge r E sw i x y c)
      (hw : TokenWalk r E sw w y z c') : TokenWalk r E sw (i :: w) x z (c + c')

variable {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw : ι}

/-- The map of the swap index on tokens. -/
theorem letterTokens_self (Ω : Finset Nat) : letterTokens r E sw sw Ω = swapTokens r Ω := by
  simp [letterTokens]

/-- The map of a letter other than `S` on tokens. -/
theorem letterTokens_of_ne {i : ι} (h : i ≠ sw) (Ω : Finset Nat) :
    letterTokens r E sw i Ω = flowTokens r (E i) Ω := by
  simp [letterTokens, h]

/-- `Φ_{w w'} = Φ_{w'} ∘ Φ_w`. -/
theorem wordTokens_append (w w' : List ι) (Ω : Finset Nat) :
    wordTokens r E sw (w ++ w') Ω = wordTokens r E sw w' (wordTokens r E sw w Ω) := by
  simp only [wordTokens, List.foldl_append]

/-- `Φ` of a word of one letter. -/
theorem wordTokens_singleton (i : ι) (Ω : Finset Nat) :
    wordTokens r E sw [i] Ω = letterTokens r E sw i Ω :=
  rfl

/-- `T_{w w'} = T_{w'} ∘ T_w`. -/
theorem wordLevels_append (w w' : List ι) (k : Nat → Nat) :
    wordLevels r E sw (w ++ w') k = wordLevels r E sw w' (wordLevels r E sw w k) := by
  simp only [wordLevels, List.foldl_append]

/-- `Φ` of a letter is a set of slots. -/
theorem letterTokens_subset (i : ι) (Ω : Finset Nat) :
    letterTokens r E sw i Ω ⊆ Finset.range (2 ^ r) := by
  unfold letterTokens
  split
  · exact swapTokens_subset r Ω
  · exact flowTokens_subset r (E i) Ω

/-- `Φ_w` of a set of slots is a set of slots. -/
theorem wordTokens_subset :
    ∀ (w : List ι) {Ω : Finset Nat}, Ω ⊆ Finset.range (2 ^ r) →
      wordTokens r E sw w Ω ⊆ Finset.range (2 ^ r)
  | [], _, h => h
  | i :: w, _, _ => wordTokens_subset w (letterTokens_subset i _)

/-- The slot of a vertex is a slot. -/
theorem IsTokenVertex.lt {x : Finset Nat × Nat} (h : IsTokenVertex r E sw x) : x.2 < 2 ^ r := by
  obtain ⟨hs, w, hw⟩ := h
  rw [hw] at hs
  exact Finset.mem_range.mp (wordTokens_subset (E := E) (sw := sw) w (Finset.empty_subset _) hs)

/-- **The tokens of `T_i(k)` are `Φ_i` of the tokens of `k`**, for a letter `i` of a doubling
machine without halving slots. -/
theorem DoublingMachine.tokens_letterLevels (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (i : ι) (k : Nat → Nat) :
    tokens r (letterLevels r E sw i k) = letterTokens r E sw i (tokens r k) := by
  by_cases h : i = sw
  · subst h
    rw [letterLevels_self, letterTokens_self, tokens_swapLevels hP.one_le]
  · rw [letterLevels_of_ne h, letterTokens_of_ne h,
      (hP.machine i h).tokens_flowLevels (hH i h)]

/-- **The tokens of `T_w(k)` are `Φ_w` of the tokens of `k`.** -/
theorem DoublingMachine.tokens_wordLevels (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (w : List ι) (k : Nat → Nat) :
    tokens r (wordLevels r E sw w k) = wordTokens r E sw w (tokens r k) := by
  induction w generalizing k with
  | nil => rfl
  | cons i w ih =>
    show tokens r (wordLevels r E sw w (letterLevels r E sw i k)) =
      wordTokens r E sw w (letterTokens r E sw i (tokens r k))
    rw [ih, hP.tokens_letterLevels hH i k]

/-- **The slots `s` with `T_w(0)_s ≥ 1` form the set `Φ_w(∅)`**, a claim before Theorem
"Doubling machines". -/
theorem DoublingMachine.tokens_wordLevels_zero (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (w : List ι) :
    tokens r (wordLevels r E sw w fun _ => 0) = wordTokens r E sw w ∅ := by
  rw [hP.tokens_wordLevels hH, tokens_zero]

/-- **The target of an edge from a vertex is a vertex.** -/
theorem TokenEdge.vertex {i : ι} {x y : Finset Nat × Nat} {c : Nat}
    (hx : IsTokenVertex r E sw x) (he : TokenEdge r E sw i x y c) : IsTokenVertex r E sw y := by
  obtain ⟨hs, w, hw⟩ := hx
  cases he with
  | @move i Ω s j hi hm =>
    refine ⟨mem_flowTokens.mpr ⟨hm.2.1, Or.inr ⟨s, hs, hm⟩⟩, w ++ [i], ?_⟩
    show flowTokens r (E i) Ω = wordTokens r E sw (w ++ [i]) ∅
    rw [wordTokens_append, wordTokens_singleton, ← hw]
    exact (letterTokens_of_ne hi Ω).symm
  | @piece i Ω s j hi _ hj hd _ =>
    refine ⟨mem_flowTokens.mpr ⟨hj, Or.inl hd⟩, w ++ [i], ?_⟩
    show flowTokens r (E i) Ω = wordTokens r E sw (w ++ [i]) ∅
    rw [wordTokens_append, wordTokens_singleton, ← hw]
    exact (letterTokens_of_ne hi Ω).symm
  | @swap Ω s =>
    refine ⟨Finset.mem_image_of_mem _ hs, w ++ [sw], ?_⟩
    show swapTokens r Ω = wordTokens r E sw (w ++ [sw]) ∅
    rw [wordTokens_append, wordTokens_singleton, ← hw]
    exact (letterTokens_self Ω).symm

/-- A walk starts at a vertex. -/
theorem TokenWalk.vertex_left {w : List ι} {x y : Finset Nat × Nat} {c : Nat}
    (h : TokenWalk r E sw w x y c) : IsTokenVertex r E sw x := by
  cases h with
  | nil hx => exact hx
  | cons hx _ _ => exact hx

/-- A walk ends at a vertex. -/
theorem TokenWalk.vertex_right {w : List ι} {x y : Finset Nat × Nat} {c : Nat}
    (h : TokenWalk r E sw w x y c) : IsTokenVertex r E sw y := by
  induction h with
  | nil hx => exact hx
  | cons _ _ _ ih => exact ih

/-- **Walks compose**: the words are concatenated and the weights added. -/
theorem TokenWalk.append {w w' : List ι} {x y z : Finset Nat × Nat} {c c' : Nat}
    (h : TokenWalk r E sw w x y c) (h' : TokenWalk r E sw w' y z c') :
    TokenWalk r E sw (w ++ w') x z (c + c') := by
  induction h with
  | nil _ =>
    rw [Nat.zero_add]
    exact h'
  | cons hx he _ ih =>
    rw [Nat.add_assoc]
    exact .cons hx he (ih h')

/-- A walk of one edge from a vertex. -/
theorem TokenWalk.single {i : ι} {x y : Finset Nat × Nat} {c : Nat}
    (hx : IsTokenVertex r E sw x) (he : TokenEdge r E sw i x y c) :
    TokenWalk r E sw [i] x y c := by
  have h := TokenWalk.cons hx he (.nil (he.vertex hx))
  rwa [Nat.add_zero] at h

/-- **A closed walk repeated**: `m` copies of a closed walk of weight `c` form a closed walk of
weight `m c`. -/
theorem TokenWalk.iterate {w : List ι} {x : Finset Nat × Nat} {c : Nat}
    (h : TokenWalk r E sw w x x c) (m : Nat) : ∃ w', TokenWalk r E sw w' x x (m * c) := by
  induction m with
  | zero => exact ⟨[], by rw [Nat.zero_mul]; exact .nil h.vertex_left⟩
  | succ m ih =>
    obtain ⟨w', hw'⟩ := ih
    exact ⟨w ++ w', by rw [Nat.succ_mul, Nat.add_comm]; exact h.append hw'⟩

end Words

end GradedFlows
end Contraction
