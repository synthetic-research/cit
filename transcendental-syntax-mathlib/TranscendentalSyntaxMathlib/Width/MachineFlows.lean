import Mathlib.Logic.Relation
import TranscendentalSyntaxMathlib.Width.SlotForms

/-!
# Machine flows and doubling machines

The definitions of Paper IV (Resources) at main 53df42cb, Section 7.10 ("Slots and doubling"),
after Theorem "Slots", on which Lemma 7.34 ("Levels"), Theorem 7.35 ("Doubling machines") and
Corollary 7.36 ("Check-and-double flows") rest, with rows 18 to 21 of Theorem 7.12 ("Decidable
fragments").

* **Terms full to depth `r`** (`Cut.full`, `IsFull`, `slotAt`, `fullTerm`). For `r ≥ 1` and
  `n := 2^r`, a term is full to depth `r` when it is `F`-cut for the cut `F` of the `n` addresses
  of length `r`. Its slots are numbered `0` to `n - 1` from left to right: `slotAt r t s` is the
  slot `s`, and these are the slots of `Width/SlotForms.lean`, in order (`slots_full`). The term
  full to depth `r` with `g s` at each slot `s` is `fullTerm r g`, and every term full to depth
  `r` is one (`fullTerm_slotAt`). `z^[i]` is `dbls i z`.
* **The swap moves the term at the slot `s` to the slot `s̄`** (`bar`, `swapHalves_fullTerm`):
  exchanging the two halves of a term full to depth `r ≥ 1` puts at each slot `s` the term that
  was at `s̄ = s + n/2` modulo `n`.
* **Machine flows** (`MachineFlow`): a flow `[b⁻(t), b⁺(t')]`, here the pair `(t, t')`, with `t`
  and `t'` full to depth `r`; each slot of `t` a variable, a whole slot, or a pair of variables, a
  pair slot (`IsLeftSlot`); each slot of `t'` a variable `v` or its double `(v, v)`
  (`IsRightSlot`); and, in the graph that joins each slot of `t` to its variables, the variables
  of different slots of `t'` in different components (`SlotJoined`), a variable of `t'` that is
  not in `t` forming a component of its own.
* **Halving slots** (`Halving`): a slot of `t'` that is a variable that occurs in a pair slot of
  `t`.
* **Doubling machines** (`DoublingMachine`, `DoublingMachine.NoHalving`): a programme
  `f_1 + ⋯ + f_p + S` on `{b}`, `p ≥ 1`, of machine flows of depth `r ≥ 1` and the swap, read as
  the flows `E` of the core's two-literal programme with the swap at the swap index `sw`. At depth
  `1` the swap is itself a machine flow (`machineFlow_swap`).

Uses, from the core: `Term`, `Term.subst`, `Term.Absent`. From this package:
`Width/SlotForms.lean` (`Cut`, `Cut.IsCut`, `Cut.slots`, `IsSwap`). From Lean's library and
Mathlib: `Relation.EqvGen`, `List.range_add`, `List.map_congr_left`, `Nat.two_pow_pos`.
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## Terms full to depth `r` -/

/-- **The cut of the `2^r` addresses of length `r`**, with no sinks: each node of depth less than
`r` has two children. -/
def Cut.full : Nat → Cut
  | 0 => .leaf false
  | r + 1 => .node (Cut.full r) (Cut.full r)

/-- **A term full to depth `r`** (Paper IV (Resources) at main 53df42cb, Section 7.10): it is
`F`-cut for the cut `F` of the `2^r` addresses of length `r`. -/
def IsFull (r : Nat) (t : Term Symbol) : Prop :=
  (Cut.full r).IsCut t

/-- A term full to depth `r + 1` is a pair of terms full to depth `r`. -/
theorem isFull_succ_pair {r : Nat} {a b : Term Symbol} :
    IsFull (r + 1) (.pair a b) ↔ IsFull r a ∧ IsFull r b :=
  Iff.rfl

/-- A term full to depth `r + 1` is a pair. -/
theorem IsFull.eq_pair {r : Nat} {t : Term Symbol} (h : IsFull (r + 1) t) :
    ∃ a b, t = .pair a b ∧ IsFull r a ∧ IsFull r b := by
  cases t with
  | var _ => exact (h : False).elim
  | symbol _ => exact (h : False).elim
  | pair a b => exact ⟨a, b, rfl, h⟩

/-- An instance of a term full to depth `r` is full to depth `r`. -/
theorem isFull_subst (ρ : Nat → Term Symbol) : ∀ (r : Nat) {t : Term Symbol}, IsFull r t →
    IsFull r (t.subst ρ)
  | 0, _, _ => trivial
  | r + 1, _, h => by
    obtain ⟨a, b, rfl, ha, hb⟩ := h.eq_pair
    exact isFull_succ_pair.mpr ⟨isFull_subst ρ r ha, isFull_subst ρ r hb⟩

/-- **The slot `s`** of a term at depth `r`, for `s < 2^r`, numbered from left to right: the left
half holds the slots below `2^(r-1)`, the right half the others. -/
def slotAt : Nat → Term Symbol → Nat → Term Symbol
  | 0, t, _ => t
  | r + 1, .pair a b, s => if s < 2 ^ r then slotAt r a s else slotAt r b (s - 2 ^ r)
  | _ + 1, t, _ => t

/-- **The term full to depth `r` with the term `g s` at each slot `s`**, for `s < 2^r`. -/
def fullTerm : Nat → (Nat → Term Symbol) → Term Symbol
  | 0, g => g 0
  | r + 1, g => .pair (fullTerm r g) (fullTerm r fun s => g (2 ^ r + s))

/-- `2^(r+1) = 2^r + 2^r`. -/
theorem two_pow_succ_eq (r : Nat) : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
  rw [Nat.pow_succ]
  omega

/-- A slot of the left half. -/
theorem slotAt_pair_lt {r s : Nat} {a b : Term Symbol} (h : s < 2 ^ r) :
    slotAt (r + 1) (.pair a b) s = slotAt r a s := by
  simp only [slotAt, h, ↓reduceIte]

/-- A slot of the right half. -/
theorem slotAt_pair_add {r s : Nat} {a b : Term Symbol} :
    slotAt (r + 1) (.pair a b) (2 ^ r + s) = slotAt r b s := by
  simp only [slotAt, show ¬ 2 ^ r + s < 2 ^ r by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-- `fullTerm r g` is full to depth `r`. -/
theorem isFull_fullTerm : ∀ (r : Nat) (g : Nat → Term Symbol), IsFull r (fullTerm r g)
  | 0, _ => trivial
  | r + 1, g => isFull_succ_pair.mpr ⟨isFull_fullTerm r g, isFull_fullTerm r _⟩

/-- `fullTerm r g` depends only on the terms `g s` at the slots `s < 2^r`. -/
theorem fullTerm_congr : ∀ (r : Nat) {g h : Nat → Term Symbol},
    (∀ s, s < 2 ^ r → g s = h s) → fullTerm r g = fullTerm r h
  | 0, _, _, hgh => hgh 0 (Nat.two_pow_pos 0)
  | r + 1, g, h, hgh => by
    have h2 := two_pow_succ_eq r
    exact congrArg₂ Term.pair (fullTerm_congr r fun s hs => hgh s (by omega))
      (fullTerm_congr r (g := fun s => g (2 ^ r + s)) (h := fun s => h (2 ^ r + s))
        fun s hs => hgh _ (by omega))

/-- **The slot `s` of `fullTerm r g` is `g s`.** -/
theorem slotAt_fullTerm : ∀ (r : Nat) (g : Nat → Term Symbol) {s : Nat}, s < 2 ^ r →
    slotAt r (fullTerm r g) s = g s
  | 0, _, s, hs => by
    obtain rfl : s = 0 := by simpa using hs
    rfl
  | r + 1, g, s, hs => by
    have h2 := two_pow_succ_eq r
    by_cases h : s < 2 ^ r
    · exact (slotAt_pair_lt h).trans (slotAt_fullTerm r g h)
    · obtain ⟨s', rfl⟩ : ∃ s', s = 2 ^ r + s' := ⟨s - 2 ^ r, by omega⟩
      exact slotAt_pair_add.trans (slotAt_fullTerm r _ (by omega))

/-- **A term full to depth `r` is `fullTerm r` of its slots.** -/
theorem fullTerm_slotAt : ∀ (r : Nat) {t : Term Symbol}, IsFull r t → fullTerm r (slotAt r t) = t
  | 0, _, _ => rfl
  | r + 1, _, h => by
    obtain ⟨a, b, rfl, ha, hb⟩ := h.eq_pair
    exact congrArg₂ Term.pair
      ((fullTerm_congr r fun _ hs => slotAt_pair_lt hs).trans (fullTerm_slotAt r ha))
      ((fullTerm_congr r fun _ _ => slotAt_pair_add).trans (fullTerm_slotAt r hb))

/-- Two terms full to depth `r` with the same slots are equal. -/
theorem fullTerm_inj {r : Nat} {g h : Nat → Term Symbol} (e : fullTerm r g = fullTerm r h)
    {s : Nat} (hs : s < 2 ^ r) : g s = h s := by
  rw [← slotAt_fullTerm r g hs, e, slotAt_fullTerm r h hs]

/-- Substitution acts slot by slot. -/
theorem subst_fullTerm (ρ : Nat → Term Symbol) : ∀ (r : Nat) (g : Nat → Term Symbol),
    (fullTerm r g).subst ρ = fullTerm r fun s => (g s).subst ρ
  | 0, _ => rfl
  | r + 1, g => congrArg₂ Term.pair (subst_fullTerm ρ r g) (subst_fullTerm ρ r _)

/-- The slots of an instance of a term full to depth `r` are the instances of its slots. -/
theorem slotAt_subst {r : Nat} {t : Term Symbol} (ht : IsFull r t) (ρ : Nat → Term Symbol)
    {s : Nat} (hs : s < 2 ^ r) : slotAt r (t.subst ρ) s = (slotAt r t s).subst ρ := by
  calc slotAt r (t.subst ρ) s = slotAt r ((fullTerm r (slotAt r t)).subst ρ) s := by
        rw [fullTerm_slotAt r ht]
    _ = (slotAt r t s).subst ρ := by rw [subst_fullTerm, slotAt_fullTerm r _ hs]

/-- **The slots are those of `Width/SlotForms.lean`, numbered from left to right**: the slots of
a term full to depth `r` at the cut `Cut.full r` are its slots `0` to `2^r - 1`, in order, none a
sink. -/
theorem slots_full : ∀ (r : Nat) {t : Term Symbol}, IsFull r t →
    (Cut.full r).slots t = (List.range (2 ^ r)).map fun s => (false, slotAt r t s)
  | 0, _, _ => rfl
  | r + 1, _, h => by
    obtain ⟨a, b, rfl, ha, hb⟩ := h.eq_pair
    show (Cut.full r).slots a ++ (Cut.full r).slots b = _
    rw [slots_full r ha, slots_full r hb, two_pow_succ_eq, List.range_add, List.map_append,
      List.map_map]
    congr 1
    · exact List.map_congr_left fun s hs => by rw [slotAt_pair_lt (List.mem_range.mp hs)]
    · exact List.map_congr_left fun s _ => by
        simp only [Function.comp_apply, slotAt_pair_add]

/-! ## Doubles and the swap -/

/-- **`z^[i]`**: `z^[0] := z` and `z^[i+1] := (z^[i], z^[i])`. -/
def dbls : Nat → Term Symbol → Term Symbol
  | 0, z => z
  | i + 1, z => .pair (dbls i z) (dbls i z)

/-- `z^[i + j] = (z^[j])^[i]`. -/
theorem dbls_add : ∀ (i j : Nat) (z : Term Symbol), dbls (i + j) z = dbls i (dbls j z)
  | 0, j, z => by
    show dbls (0 + j) z = dbls j z
    rw [Nat.zero_add]
  | i + 1, j, z => by
    rw [show i + 1 + j = i + j + 1 by omega]
    exact congrArg₂ Term.pair (dbls_add i j z) (dbls_add i j z)

/-- Substitution commutes with doubling. -/
theorem subst_dbls (ρ : Nat → Term Symbol) : ∀ (i : Nat) (z : Term Symbol),
    (dbls i z).subst ρ = dbls i (z.subst ρ)
  | 0, _ => rfl
  | i + 1, z => congrArg₂ Term.pair (subst_dbls ρ i z) (subst_dbls ρ i z)

/-- **The slot `s̄` opposite to the slot `s`** at depth `r`: `s + n/2` modulo `n`, for `n = 2^r`. -/
def bar (r s : Nat) : Nat :=
  (s + 2 ^ r / 2) % 2 ^ r

/-- `s̄` is a slot. -/
theorem bar_lt (r s : Nat) : bar r s < 2 ^ r :=
  Nat.mod_lt _ (Nat.two_pow_pos r)

/-- `2^(r+1) / 2 = 2^r`. -/
theorem two_pow_succ_div_two (r : Nat) : 2 ^ (r + 1) / 2 = 2 ^ r := by
  rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]

/-- The slot opposite to a slot of the left half. -/
theorem bar_of_lt {r s : Nat} (hs : s < 2 ^ r) : bar (r + 1) s = 2 ^ r + s := by
  have h2 := two_pow_succ_eq r
  have h3 : s + 2 ^ r < 2 ^ (r + 1) := by omega
  rw [bar, two_pow_succ_div_two, Nat.mod_eq_of_lt h3, Nat.add_comm]

/-- The slot opposite to a slot of the right half. -/
theorem bar_add {r s : Nat} (hs : s < 2 ^ r) : bar (r + 1) (2 ^ r + s) = s := by
  have h2 := two_pow_succ_eq r
  have h3 : s < 2 ^ (r + 1) := by omega
  rw [bar, two_pow_succ_div_two, show 2 ^ r + s + 2 ^ r = s + 2 ^ (r + 1) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt h3]

/-- `s̄̄ = s`. -/
theorem bar_bar {r s : Nat} (hr : 1 ≤ r) (hs : s < 2 ^ r) : bar r (bar r s) = s := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have h2 := two_pow_succ_eq r
  by_cases h : s < 2 ^ r
  · rw [bar_of_lt h, bar_add h]
  · obtain ⟨s', rfl⟩ : ∃ s', s = 2 ^ r + s' := ⟨s - 2 ^ r, by omega⟩
    have hs' : s' < 2 ^ r := by omega
    rw [bar_add hs', bar_of_lt hs']

/-- **The swap moves the term at the slot `s` to the slot `s̄`**: exchanging the two halves of
`fullTerm (r + 1) g` gives the term full to depth `r + 1` with `g s̄` at each slot `s`. -/
theorem swapHalves_fullTerm (r : Nat) (g : Nat → Term Symbol) :
    Term.pair (fullTerm r fun s => g (2 ^ r + s)) (fullTerm r g) =
      fullTerm (r + 1) fun s => g (bar (r + 1) s) :=
  congrArg₂ Term.pair (fullTerm_congr r fun _ hs => by rw [bar_of_lt hs])
    (fullTerm_congr r fun _ hs => by beta_reduce; rw [bar_add hs])

/-! ## Machine flows -/

/-- **A slot of the left argument of a machine flow**: a variable, a *whole* slot, or a pair of
variables, a *pair* slot. -/
def IsLeftSlot (a : Term Symbol) : Prop :=
  (∃ y, a = .var y) ∨ ∃ y y', a = .pair (.var y) (.var y')

/-- **A slot of the right argument of a machine flow**: a variable `v` or its double `(v, v)`. -/
def IsRightSlot (a : Term Symbol) : Prop :=
  ∃ v, a = .var v ∨ a = .pair (.var v) (.var v)

/-- `1` when the term is a pair and `0` otherwise: `pr_s` at a slot `s` of the left argument of a
machine flow, `dbl_j` at a slot `j` of its right argument. -/
def pairBit : Term Symbol → Nat
  | .pair _ _ => 1
  | _ => 0

/-- **The variable `v_j` of a slot of the right argument**: `v` for `v` and for `(v, v)`. -/
def slotVar : Term Symbol → Nat
  | .var v => v
  | .pair (.var v) _ => v
  | _ => 0

/-- The variables `x` and `x'` **meet** at a slot `s < 2^r` of `t` that lies in the set `A` of
slots: both occur in that slot. -/
def SlotLinked (r : Nat) (t : Term Symbol) (A : Nat → Prop) (x x' : Nat) : Prop :=
  ∃ s, s < 2 ^ r ∧ A s ∧ ¬ Term.Absent x (slotAt r t s) ∧ ¬ Term.Absent x' (slotAt r t s)

/-- **Two variables lie in one component** of the graph that joins each slot of `t` in the set
`A` of slots to its variables; a variable in no such slot forms a component of its own. -/
def SlotJoined (r : Nat) (t : Term Symbol) (A : Nat → Prop) : Nat → Nat → Prop :=
  Relation.EqvGen (SlotLinked r t A)

/-- **A machine flow of depth `r`** (Paper IV (Resources) at main 53df42cb, Section 7.10): a flow
`[b⁻(t), b⁺(t')]`, here the pair `(t, t')`, such that `t` and `t'` are full to depth `r`; each
slot of `t` is a whole slot or a pair slot; each slot of `t'` is a variable `v` or its double
`(v, v)`; and, in the graph that joins each slot of `t` to its variables, the variables of
different slots of `t'` lie in different components, a variable of `t'` that is not in `t` forming
a component of its own. -/
structure MachineFlow (r : Nat) (f : Term Symbol × Term Symbol) : Prop where
  /-- `t` is full to depth `r`. -/
  full_left : IsFull r f.1
  /-- `t'` is full to depth `r`. -/
  full_right : IsFull r f.2
  /-- Each slot of `t` is a whole slot or a pair slot. -/
  left : ∀ s, s < 2 ^ r → IsLeftSlot (slotAt r f.1 s)
  /-- Each slot of `t'` is a variable or its double. -/
  right : ∀ j, j < 2 ^ r → IsRightSlot (slotAt r f.2 j)
  /-- The variables of different slots of `t'` lie in different components. -/
  apart : ∀ j j', j < 2 ^ r → j' < 2 ^ r → j ≠ j' →
    ¬ SlotJoined r f.1 (fun _ => True) (slotVar (slotAt r f.2 j)) (slotVar (slotAt r f.2 j'))

/-- **A halving slot** `j` of a flow at depth `r`: the slot `j` of `t'` is a variable that occurs
in a pair slot of `t`. -/
def Halving (r : Nat) (f : Term Symbol × Term Symbol) (j : Nat) : Prop :=
  ∃ v, slotAt r f.2 j = .var v ∧
    ∃ s, s < 2 ^ r ∧ pairBit (slotAt r f.1 s) = 1 ∧ ¬ Term.Absent v (slotAt r f.1 s)

/-- **A doubling machine of depth `r`** (Paper IV (Resources) at main 53df42cb, Section 7.10): a
programme `f_1 + ⋯ + f_p + S` on `{b}`, `p ≥ 1`, of machine flows of depth `r ≥ 1` and the swap,
read as the flows `E` of the core's two-literal programme, with the swap at the swap index `sw`;
the other indices are the letters other than `S`. At depth `1` some `f_i` may be the swap. -/
structure DoublingMachine (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι) : Prop where
  /-- The depth is at least `1`. -/
  one_le : 1 ≤ r
  /-- The flow of the swap index is the swap. -/
  swap : IsSwap (E sw)
  /-- The flow of each other index is a machine flow of depth `r`. -/
  machine : ∀ i, i ≠ sw → MachineFlow r (E i)
  /-- `p ≥ 1`: some index is not the swap index. -/
  other : ∃ i, i ≠ sw

/-- **A doubling machine without halving slots**: no flow other than the swap has one. -/
def DoublingMachine.NoHalving (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι) : Prop :=
  ∀ i, i ≠ sw → ∀ j, j < 2 ^ r → ¬ Halving r (E i) j

/-- Two variables that meet at a slot holding one variable are equal. -/
theorem eq_of_slotLinked_vars {r : Nat} {t : Term Symbol} {A : Nat → Prop}
    (h : ∀ s, s < 2 ^ r → ∃ y, slotAt r t s = .var y) {x x' : Nat} (hl : SlotLinked r t A x x') :
    x = x' := by
  obtain ⟨s, hs, -, hx, hx'⟩ := hl
  obtain ⟨y, hy⟩ := h s hs
  rw [hy] at hx hx'
  have e₁ : y = x := Classical.byContradiction hx
  have e₂ : y = x' := Classical.byContradiction hx'
  exact e₁.symm.trans e₂

/-- **At depth `1` the swap is itself a machine flow.** -/
theorem machineFlow_swap {e : Term Symbol × Term Symbol} (h : IsSwap e) : MachineFlow 1 e := by
  obtain ⟨y, y', hne, rfl⟩ := h
  have two : ∀ s : Nat, s < 2 ^ 1 → s = 0 ∨ s = 1 := fun s hs => by
    have : s < 2 := hs
    omega
  have hs : ∀ (a b : Term Symbol) (s : Nat), s < 2 ^ 1 →
      slotAt 1 (.pair a b) s = a ∨ slotAt 1 (.pair a b) s = b := by
    intro a b s hs
    rcases two s hs with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have key : ∀ x x',
      SlotJoined 1 (Term.pair (.var y) (.var y') : Term Symbol) (fun _ => True) x x' → x = x' := by
    intro x x' hJ
    unfold SlotJoined at hJ
    induction hJ with
    | rel _ _ hl =>
      refine eq_of_slotLinked_vars (fun s hs' => ?_) hl
      rcases hs _ _ s hs' with e | e <;> rw [e]
      · exact ⟨y, rfl⟩
      · exact ⟨y', rfl⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨isFull_succ_pair.mpr ⟨trivial, trivial⟩, isFull_succ_pair.mpr ⟨trivial, trivial⟩,
    fun s hs' => ?_, fun j hj => ?_, fun j j' hj hj' hjj' hJ => ?_⟩
  · rcases hs _ _ s hs' with e | e <;> rw [e]
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inl ⟨y', rfl⟩
  · rcases hs _ _ j hj with e | e <;> rw [e]
    · exact ⟨y', Or.inl rfl⟩
    · exact ⟨y, Or.inl rfl⟩
  · have he := key _ _ hJ
    rcases two j hj with rfl | rfl <;> rcases two j' hj' with rfl | rfl
    · exact hjj' rfl
    · exact hne he.symm
    · exact hne he
    · exact hjj' rfl

end GradedFlows
end Contraction
