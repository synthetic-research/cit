import TranscendentalSyntaxMathlib.Width.DoubleSlots
import TranscendentalSyntaxMathlib.Width.MachineLeastHeights

/-!
# Check-and-double flows

Corollary 7.36 ("Check-and-double flows") of Paper IV (Resources) at main 895134e0, Section 7.10
("Slots and doubling"), for a doubling machine `P = f_1 + ⋯ + f_p + S` on `{b}` whose flows
`f_1, …, f_p` are check-and-double flows, with `L` its largest level, `n = 2^r` and `q` the number
of the slots at which one of these flows has a double: `P` satisfies (H) exactly when its levels
are bounded; when they are, `L ≤ 1 + q 2^(n-1)`, the least `d` such that `P` satisfies `H_d` is
`r + L + 1` if some vector `T_w(0)` has the level `L` at the checked slot of a check of a flow of
`P`, and `r + L` otherwise, and `P` satisfies `H_{r + q 2^(n-1) + 2}`; and `P` satisfies (H) when
its levels are at most `1`. The bound on `L` and `H_{r + q 2^(n-1) + 2}` hold for every doubling
machine without halving slots whose levels are bounded (`Width/DoubleSlots.lean`).

* **Checks** (`IsCheck`, `CheckAndDoubleFlow`, `IsCheckAndDoubleFlow`,
  `CheckAndDouble`): a check `(c, e, o)` of a flow `[b⁻(t), b⁺(t')]`, with the
  variables `y` and `y'`, has `(y, y')` or `(y', y)` at the pair slot `c` of `t`, `y` at the whole
  slot `e` of `t`, and `(y', y')` at the slot `o` of `t'`. The structure keeps the clauses of the
  paper's definition that do not follow from the others; the others are lemmas. The paper's `y_i`
  and `y'_i` are read as different variables (`IsCheck.ne`).
* **The clauses that follow** (`CheckAndDoubleFlow.exists_c_eq`, `CheckAndDoubleFlow.c_ne_e`,
  `CheckAndDoubleFlow.e_inj`, `CheckAndDoubleFlow.absent_right`, `CheckAndDoubleFlow.eq_o`,
  `CheckAndDoubleFlow.other_right`, `CheckAndDoubleFlow.var_right`,
  `CheckAndDoubleFlow.isCheck_iff`, `CheckAndDoubleFlow.not_halving`,
  `CheckAndDouble.noHalving`): the pair slots of `t` are the slots `c_i`; the
  slots `e_i` are all different, and different from the `c_i`; `y_i` does not occur in `t'`, and
  `y'_i` occurs there only at `o_i`; the variable of a whole slot of `t` occurs in `t'` at most
  once, as a slot; every slot of `t'` other than the `o_i` holds a variable that occurs nowhere
  else in `t'`; the checks are the data that satisfy `IsCheck`; and there is no halving slot. The
  clauses on `t'` come from `MachineFlow.apart`: `y_i` and `y'_i` are joined, at `c_i`, to the
  variable `y'_i` of the double at `o_i`.
* **The least `d`** (`eq_of_slotJoined_of_isolated`, `IsCheck.le_pieceLevel_y`,
  `CheckAndDoubleFlow.pieceLevel_y_le`, `CheckAndDouble.exists_pieceLevel_eq_iff`):
  at `k = T_w(0)`, the variables of the pair slots of a flow `f` are the `y_i` and `y'_i` of its
  checks, and `a_k(y'_i) < L`, as `1 + a_k(y'_i) = T_{w f}(0)_{o_i} ≤ L`. When `k_{c_i} ≥ 1`, `y_i`
  and `y'_i` are joined at `c_i`, so `a_k(y_i) = a_k(y'_i)`; when `k_{c_i} = 0`, the kept slots
  that hold `y_i` are the whole slot `e_i`, so `a_k(y_i) ≤ k_{e_i}`; and always
  `k_{e_i} ≤ a_k(y_i) ≤ L`. So `a_k(u) = L` for a variable `u` of a pair slot of `f` exactly when
  `k_{e_i} = L` for a check of `f`, and Theorem 7.35(2) gives the least `d`.
* **Corollary 7.36** (`CheckAndDouble.satisfiesH_iff_bddAbove`,
  `CheckAndDouble.largestLevel_le`,
  `CheckAndDouble.isLeast_of_checked`,
  `CheckAndDouble.isLeast_of_not_checked`,
  `CheckAndDouble.satisfiesHeight`,
  `CheckAndDouble.satisfiesH_of_le_one`): (H) and the levels by Theorem 7.35(1),
  the bounds by `Width/DoubleSlots.lean`, and the least `d` by Theorem 7.35(2).

Uses, from the core: `ResourceInteraction.programme`; `Term`, `Term.Absent`, `Term.var.inj`,
`Term.pair.inj`. From this package: `Width/MachineFlows.lean` (`MachineFlow`,
`MachineFlow.apart`, `MachineFlow.right`, `IsRightSlot`, `Halving`, `DoublingMachine`,
`DoublingMachine.NoHalving`, `SlotLinked`, `SlotJoined`, `slotAt`, `slotVar`, `pairBit`),
`Width/MachineLevels.lean` (`KeptSlot`, `InPiece`, `mem_pieceSlots`, `pieceLevel`,
`pieceLevel_eq_of_slotJoined`, `wordLevels`, `wordLevels_concat`, `letterLevels_of_ne`, `levels`,
`largestLevel`), `Width/TokenGraph.lean` (`le_pieceLevel`, `flowLevels_double`),
`Width/TokenWalks.lean` (`isGreatest_largestLevel`), `Width/MachineHeights.lean`
(`pieceLevel_le`, `DoublingMachine.satisfiesHeight_of_bddAbove`), `Width/DoublingMachines.lean`
(`DoublingMachine.bddAbove_levels_of_satisfiesH`), `Width/MachineLeastHeights.lean`
(`DoublingMachine.isLeast_of_pieceLevel_eq`, `DoublingMachine.isLeast_of_pieceLevel_ne`),
`Width/DoubleSlots.lean` (`doubleSlots`, `DoublingMachine.largestLevel_le_doubleSlots`,
`DoublingMachine.satisfiesHeight_doubleSlots`), `Width/WordMatchings.lean` (`flowsOn`) and
`Width/Matchings.lean` (`SatisfiesH`, `SatisfiesHeight`, `SatisfiesHeight.satisfiesH`). From
Mathlib: `Relation.EqvGen`, `Finset.sup_le`, `Function.Injective`, `IsLeast` and `BddAbove`.
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourceInteraction

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## Checks -/

/-- A variable occurs in the term `x` exactly when it is `x`. -/
theorem not_absent_var_iff {a x : Nat} : ¬ Term.Absent a (.var x : Term Symbol) ↔ a = x :=
  ⟨fun h => Classical.byContradiction fun hne => h fun e => hne e.symm, fun e h => h e.symm⟩

/-- The variables of the pair `(x, x')` of variables are `x` and `x'`. -/
theorem not_absent_pair_iff {a x x' : Nat} :
    ¬ Term.Absent a (.pair (.var x) (.var x') : Term Symbol) ↔ a = x ∨ a = x' := by
  show ¬ (x ≠ a ∧ x' ≠ a) ↔ _
  constructor
  · intro h
    by_cases hx : a = x
    · exact Or.inl hx
    · exact Or.inr (Classical.byContradiction fun hx' =>
        h ⟨fun e => hx e.symm, fun e => hx' e.symm⟩)
  · rintro (rfl | rfl) h
    · exact h.1 rfl
    · exact h.2 rfl

/-- A variable that occurs in a slot of the right argument of a machine flow is the variable of
the slot. -/
theorem slotVar_eq_of_not_absent {a : Term Symbol} (ha : IsRightSlot a) {x : Nat}
    (hx : ¬ Term.Absent x a) : slotVar a = x := by
  obtain ⟨v, rfl | rfl⟩ := ha
  · exact (not_absent_var_iff.mp hx).symm
  · exact ((not_absent_pair_iff.mp hx).elim id id).symm

/-- **A check** `(c, e, o)` of a flow `f = [b⁻(t), b⁺(t')]` of depth `r`, with the variables `y`
and `y'`: the pair slot `c` of `t` holds `(y, y')` or `(y', y)`, the whole slot `e` of `t` holds
`y`, and the slot `o` of `t'` holds the double `(y', y')`. The flow *checks* `y` at `c` against
`e`, its *checked slot*, and *doubles* the other half into `o`. The paper names the variables `y_i`
and `y'_i`; we read them as different (`ne`). -/
structure IsCheck (r : Nat) (f : Term Symbol × Term Symbol) (c e o y y' : Nat) : Prop where
  /-- `c` is a slot. -/
  c_lt : c < 2 ^ r
  /-- `e` is a slot. -/
  e_lt : e < 2 ^ r
  /-- `o` is a slot. -/
  o_lt : o < 2 ^ r
  /-- The two variables are different. -/
  ne : y ≠ y'
  /-- The slot `c` of `t` holds `(y, y')` or `(y', y)`. -/
  pair : slotAt r f.1 c = .pair (.var y) (.var y') ∨ slotAt r f.1 c = .pair (.var y') (.var y)
  /-- The slot `e` of `t` holds `y`. -/
  whole : slotAt r f.1 e = .var y
  /-- The slot `o` of `t'` holds `(y', y')`. -/
  double : slotAt r f.2 o = .pair (.var y') (.var y')

/-- **A check-and-double flow** of depth `r`, with the checks `(c_i, e_i, o_i)` and the variables
`y_i` and `y'_i`, for `i < m`: a machine flow `f = [b⁻(t), b⁺(t')]` whose doubles are at the slots
`o_i` of `t'`, `m ≥ 1`, with the checks `(c_i, e_i, o_i)`, where the slots `c_i` are all different,
`y_i` occurs in `t` only at `c_i` and `e_i` and `y'_i` only at `c_i`, and every other slot of `t`
holds a variable with one place in `t`. The other clauses of the paper's definition follow: the
slots `e_i` are all different, and no `c_i` is an `e_{i'}` (`CheckAndDoubleFlow.e_inj`,
`CheckAndDoubleFlow.c_ne_e`); `y_i` does not occur in `t'`, and `y'_i` occurs there only at `o_i`
(`CheckAndDoubleFlow.absent_right`, `CheckAndDoubleFlow.eq_o`); the variable of a whole slot of
`t` occurs in `t'` at most once, as a slot (`CheckAndDoubleFlow.other_right`); and every other
slot of `t'` holds a variable that occurs nowhere else in `t'` (`CheckAndDoubleFlow.var_right`). -/
structure CheckAndDoubleFlow (r : Nat) (f : Term Symbol × Term Symbol) (m : Nat)
    (c e o y y' : Fin m → Nat) : Prop where
  /-- `f` is a machine flow of depth `r`. -/
  machine : MachineFlow r f
  /-- `f` has a check. -/
  pos : 0 < m
  /-- Each `(c_i, e_i, o_i)` is a check, with the variables `y_i` and `y'_i`. -/
  check : ∀ i, IsCheck r f (c i) (e i) (o i) (y i) (y' i)
  /-- Each double of `t'` is at some `o_i`. -/
  doubles : ∀ j, j < 2 ^ r → pairBit (slotAt r f.2 j) = 1 → ∃ i, o i = j
  /-- The slots `c_i` are all different. -/
  c_inj : Function.Injective c
  /-- `y_i` occurs in `t` only at `c_i` and `e_i`. -/
  only_y : ∀ i s, s < 2 ^ r → ¬ Term.Absent (y i) (slotAt r f.1 s) → s = c i ∨ s = e i
  /-- `y'_i` occurs in `t` only at `c_i`. -/
  only_y' : ∀ i s, s < 2 ^ r → ¬ Term.Absent (y' i) (slotAt r f.1 s) → s = c i
  /-- Every other slot of `t` holds a variable with one place in `t`. -/
  other : ∀ s, s < 2 ^ r → (∀ i, c i ≠ s ∧ e i ≠ s) →
    ∃ x, slotAt r f.1 s = .var x ∧ ∀ s', s' < 2 ^ r → ¬ Term.Absent x (slotAt r f.1 s') → s' = s

/-- **`f` is a check-and-double flow** of depth `r`, with some checks. -/
def IsCheckAndDoubleFlow (r : Nat) (f : Term Symbol × Term Symbol) : Prop :=
  ∃ (m : Nat) (c e o y y' : Fin m → Nat), CheckAndDoubleFlow r f m c e o y y'

/-- **The flows of a doubling machine other than `S` are check-and-double flows.** -/
def CheckAndDouble (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι) :
    Prop :=
  ∀ i, i ≠ sw → IsCheckAndDoubleFlow r (E i)

section Check

variable {r : Nat} {f : Term Symbol × Term Symbol}

/-- The variables of the pair slot of a check are `y` and `y'`. -/
theorem IsCheck.not_absent_iff {c e o y y' : Nat} (h : IsCheck r f c e o y y') {x : Nat} :
    ¬ Term.Absent x (slotAt r f.1 c) ↔ x = y ∨ x = y' := by
  rcases h.pair with hc | hc <;> rw [hc, not_absent_pair_iff]
  exact or_comm

/-- `y` and `y'` meet at the pair slot `c` of a check, when it lies in `A`. -/
theorem IsCheck.slotLinked {c e o y y' : Nat} (h : IsCheck r f c e o y y') {A : Nat → Prop}
    (hA : A c) : SlotLinked r f.1 A y y' :=
  ⟨c, h.c_lt, hA, h.not_absent_iff.mpr (Or.inl rfl), h.not_absent_iff.mpr (Or.inr rfl)⟩

/-- `k_e ≤ a_k(y)` at a check: the checked slot `e` lies in the piece of `y`. -/
theorem IsCheck.le_pieceLevel_y {c e o y y' : Nat} (h : IsCheck r f c e o y y')
    (k : Nat → Nat) : k e ≤ pieceLevel r f.1 k y := by
  have hp : pairBit (slotAt r f.1 e) = 0 := by
    rw [h.whole]
    rfl
  have hin : InPiece r f.1 k y e :=
    ⟨h.e_lt, Or.inl hp, y, by rw [h.whole]; exact not_absent_var_iff.mpr rfl,
      Relation.EqvGen.refl _⟩
  have := le_pieceLevel hin
  rwa [hp, Nat.sub_zero] at this

/-- **A variable that occurs in the slots of `A` only as whole slots of its own is joined to no
other variable.** -/
theorem eq_of_slotJoined_of_isolated {t : Term Symbol} {A : Nat → Prop} {v : Nat}
    (h : ∀ s, s < 2 ^ r → A s → ¬ Term.Absent v (slotAt r t s) → slotAt r t s = .var v) {x : Nat}
    (hx : SlotJoined r t A x v) : x = v := by
  have key : ∀ a b, SlotJoined r t A a b → (a = v ↔ b = v) := by
    intro a b hab
    induction hab with
    | rel a b hl =>
      obtain ⟨s, hs, hA, ha, hb⟩ := hl
      constructor
      · intro e
        rw [e] at ha
        rw [h s hs hA ha] at hb
        exact not_absent_var_iff.mp hb
      · intro e
        rw [e] at hb
        rw [h s hs hA hb] at ha
        exact not_absent_var_iff.mp ha
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key x v hx).mpr rfl

end Check

section Flow

variable {r : Nat} {f : Term Symbol × Term Symbol} {m : Nat} {c e o y y' : Fin m → Nat}

/-- **The pair slots of `t` are the slots `c_i`**: the slots `e_i` and the other slots hold
variables. -/
theorem CheckAndDoubleFlow.exists_c_eq (h : CheckAndDoubleFlow r f m c e o y y') {s : Nat}
    (hs : s < 2 ^ r) (hp : pairBit (slotAt r f.1 s) = 1) : ∃ i, c i = s := by
  by_contra hno
  by_cases he : ∃ i, e i = s
  · obtain ⟨i, rfl⟩ := he
    rw [(h.check i).whole] at hp
    simp [pairBit] at hp
  · obtain ⟨x, hx, -⟩ := h.other s hs fun i => ⟨fun hc => hno ⟨i, hc⟩, fun he' => he ⟨i, he'⟩⟩
    rw [hx] at hp
    simp [pairBit] at hp

/-- No `c_i` is an `e_{i'}`: the first is a pair slot, the second a whole slot. -/
theorem CheckAndDoubleFlow.c_ne_e (h : CheckAndDoubleFlow r f m c e o y y') (i i' : Fin m) :
    c i ≠ e i' := fun he => by
  have hp := (h.check i).pair
  rw [he, (h.check i').whole] at hp
  rcases hp with hp | hp <;> cases hp

/-- The slots `e_i` are all different: `e_i = e_{i'}` puts `y_{i'} = y_i` at `c_{i'}`, so
`c_{i'} = c_i`. -/
theorem CheckAndDoubleFlow.e_inj (h : CheckAndDoubleFlow r f m c e o y y') :
    Function.Injective e := fun i i' he => by
  have hw := (h.check i).whole
  rw [he, (h.check i').whole] at hw
  have hc := (h.check i').not_absent_iff.mpr (Or.inl (Term.var.inj hw).symm)
  rcases h.only_y i (c i') (h.check i').c_lt hc with hci | hci
  · exact (h.c_inj hci).symm
  · exact absurd hci (h.c_ne_e i' i)

/-- **`y_i` does not occur in `t'`**: the slot `o_i` holds `(y'_i, y'_i)`, and the variable of
another slot of `t'` is not joined to `y'_i` (`MachineFlow.apart`), while `y_i` is, at `c_i`. -/
theorem CheckAndDoubleFlow.absent_right (h : CheckAndDoubleFlow r f m c e o y y') (i : Fin m)
    {j : Nat} (hj : j < 2 ^ r) : Term.Absent (y i) (slotAt r f.2 j) := by
  have hc := h.check i
  by_contra hx
  by_cases hjo : j = o i
  · rw [hjo, hc.double, not_absent_pair_iff] at hx
    exact hc.ne (hx.elim id id)
  · apply h.machine.apart j (o i) hj hc.o_lt hjo
    rw [slotVar_eq_of_not_absent (h.machine.right j hj) hx, hc.double]
    exact Relation.EqvGen.rel _ _ (hc.slotLinked trivial)

/-- **`y'_i` occurs in `t'` only at `o_i`** (`MachineFlow.apart`). -/
theorem CheckAndDoubleFlow.eq_o (h : CheckAndDoubleFlow r f m c e o y y') (i : Fin m) {j : Nat}
    (hj : j < 2 ^ r) (hx : ¬ Term.Absent (y' i) (slotAt r f.2 j)) : j = o i := by
  by_contra hjo
  apply h.machine.apart j (o i) hj (h.check i).o_lt hjo
  rw [slotVar_eq_of_not_absent (h.machine.right j hj) hx, (h.check i).double]
  exact Relation.EqvGen.refl _

/-- **The variable `x` of a whole slot of `t` occurs in `t'` at most once, as a slot**: a double
`(x, x)` would be at some `o_i`, with `x = y'_i`, which occurs in `t` only at the pair slot `c_i`;
and two slots of `t'` with the variable `x` would be joined (`MachineFlow.apart`). -/
theorem CheckAndDoubleFlow.other_right (h : CheckAndDoubleFlow r f m c e o y y') {s x : Nat}
    (hs : s < 2 ^ r) (hx : slotAt r f.1 s = .var x) {j : Nat} (hj : j < 2 ^ r)
    (hxj : ¬ Term.Absent x (slotAt r f.2 j)) :
    slotAt r f.2 j = .var x ∧ ∀ j', j' < 2 ^ r → ¬ Term.Absent x (slotAt r f.2 j') → j' = j := by
  have hv := slotVar_eq_of_not_absent (h.machine.right j hj) hxj
  refine ⟨?_, fun j' hj' hxj' => Classical.byContradiction fun hne =>
    h.machine.apart j' j hj' hj hne ?_⟩
  · obtain ⟨v, hv' | hv'⟩ := h.machine.right j hj
    · rw [hv'] at hv ⊢
      rw [show v = x from hv]
    · obtain ⟨i, hi⟩ := h.doubles j hj (by rw [hv']; rfl)
      have hd := (h.check i).double
      rw [hi, hv'] at hd
      rw [hv'] at hv
      have hy : y' i = x := (Term.var.inj (Term.pair.inj hd).1).symm.trans hv
      have hc := h.only_y' i s hs (by rw [hx, hy]; exact not_absent_var_iff.mpr rfl)
      have hp := (h.check i).pair
      rw [← hc, hx] at hp
      rcases hp with hp | hp <;> cases hp
  · rw [slotVar_eq_of_not_absent (h.machine.right j' hj') hxj', hv]
    exact Relation.EqvGen.refl _

/-- **Every slot of `t'` other than the `o_i` holds a variable that occurs nowhere else in `t'`**
(`MachineFlow.apart`). -/
theorem CheckAndDoubleFlow.var_right (h : CheckAndDoubleFlow r f m c e o y y') {j : Nat}
    (hj : j < 2 ^ r) (hne : ∀ i, o i ≠ j) : ∃ v, slotAt r f.2 j = .var v ∧
      ∀ j', j' < 2 ^ r → ¬ Term.Absent v (slotAt r f.2 j') → j' = j := by
  obtain ⟨v, hv | hv⟩ := h.machine.right j hj
  · refine ⟨v, hv, fun j' hj' hvj' => Classical.byContradiction fun hj'j =>
      h.machine.apart j' j hj' hj hj'j ?_⟩
    rw [slotVar_eq_of_not_absent (h.machine.right j' hj') hvj', hv]
    exact Relation.EqvGen.refl _
  · obtain ⟨i, hi⟩ := h.doubles j hj (by rw [hv]; rfl)
    exact absurd hi (hne i)

/-- **The checks of a check-and-double flow are the data that satisfy `IsCheck`**: a double
`(y', y')` of `t'` is at some `o_i`, so `y' = y'_i`; `y'_i` occurs in `t` only at `c_i`, so the
pair slot is `c_i`, and the other variable is `y_i`; and `y_i` occurs at a whole slot only at
`e_i`. -/
theorem CheckAndDoubleFlow.isCheck_iff (h : CheckAndDoubleFlow r f m c e o y y')
    {c₀ e₀ o₀ y₀ y'₀ : Nat} : IsCheck r f c₀ e₀ o₀ y₀ y'₀ ↔
      ∃ i, c i = c₀ ∧ e i = e₀ ∧ o i = o₀ ∧ y i = y₀ ∧ y' i = y'₀ := by
  constructor
  · intro h₀
    obtain ⟨i, hi⟩ := h.doubles o₀ h₀.o_lt (by rw [h₀.double]; rfl)
    have hc := h.check i
    have hd := hc.double
    rw [hi, h₀.double] at hd
    have hy' : y' i = y'₀ := (Term.var.inj (Term.pair.inj hd).1).symm
    have hci : c₀ = c i :=
      h.only_y' i c₀ h₀.c_lt (by rw [hy']; exact h₀.not_absent_iff.mpr (Or.inr rfl))
    have h1 : ¬ Term.Absent y₀ (slotAt r f.1 c₀) := h₀.not_absent_iff.mpr (Or.inl rfl)
    rw [hci] at h1
    have hy : y i = y₀ := by
      rcases hc.not_absent_iff.mp h1 with e | e
      · exact e.symm
      · exact absurd (e.trans hy') h₀.ne
    have hei : e₀ = e i := by
      rcases h.only_y i e₀ h₀.e_lt (by rw [h₀.whole, hy]; exact not_absent_var_iff.mpr rfl) with
        e | e
      · have hp := hc.pair
        rw [← e, h₀.whole] at hp
        rcases hp with hp | hp <;> cases hp
      · exact e
    exact ⟨i, hci.symm, hei.symm, hi, hy, hy'⟩
  · rintro ⟨i, rfl, rfl, rfl, rfl, rfl⟩
    exact h.check i

/-- **A check-and-double flow has no halving slot**: its pair slots are the slots `c_i`, whose
variables are joined to the variable `y'_i` of the double at `o_i`, so by `MachineFlow.apart` no
other slot of `t'` holds them. -/
theorem CheckAndDoubleFlow.not_halving (h : CheckAndDoubleFlow r f m c e o y y') {j : Nat}
    (hj : j < 2 ^ r) : ¬ Halving r f j := by
  rintro ⟨v, hv, s, hs, hp, hvs⟩
  obtain ⟨i, rfl⟩ := h.exists_c_eq hs hp
  have hc := h.check i
  have hjo : j ≠ o i := fun e => by
    rw [e, hc.double] at hv
    cases hv
  apply h.machine.apart j (o i) hj hc.o_lt hjo
  rw [hv, hc.double]
  rcases hc.not_absent_iff.mp hvs with rfl | rfl
  · exact Relation.EqvGen.rel _ _ (hc.slotLinked trivial)
  · exact Relation.EqvGen.refl _

/-- **The piece of `y_i` once `c_i` is taken out**: if `k_{c_i} = 0`, the kept slots in which
`y_i` occurs are the whole slot `e_i`, so `a_k(y_i) ≤ k_{e_i}`. -/
theorem CheckAndDoubleFlow.pieceLevel_y_le (h : CheckAndDoubleFlow r f m c e o y y') (i : Fin m)
    {k : Nat → Nat} (hk : k (c i) = 0) : pieceLevel r f.1 k (y i) ≤ k (e i) := by
  have hc := h.check i
  have he : ∀ s, s < 2 ^ r → KeptSlot r f.1 k s → ¬ Term.Absent (y i) (slotAt r f.1 s) →
      s = e i := by
    intro s hs hks hys
    rcases h.only_y i s hs hys with rfl | rfl
    · rcases hks with hp | hp
      · rcases hc.pair with h' | h' <;> rw [h'] at hp <;> simp [pairBit] at hp
      · exact absurd hk hp
    · rfl
  refine Finset.sup_le fun s hs => ?_
  obtain ⟨hs, hks, x, hx, hxy⟩ := mem_pieceSlots.mp hs
  have hxe : x = y i := eq_of_slotJoined_of_isolated
    (fun s hs hks hys => by rw [he s hs hks hys]; exact hc.whole) hxy
  rw [hxe] at hx
  rw [he s hs hks hx]
  exact Nat.sub_le _ _

end Flow

section Machine

variable {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw : ι}

/-- **A doubling machine of check-and-double flows has no halving slots.** -/
theorem CheckAndDouble.noHalving (hC : CheckAndDouble r E sw) :
    DoublingMachine.NoHalving r E sw := fun i hi _ hj => by
  obtain ⟨_, _, _, _, _, _, h⟩ := hC i hi
  exact h.not_halving hj

end Machine

/-! ## Corollary 7.36 -/

section Corollary

variable [DecidableEq ι] {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw : ι}

/-- **Corollary 7.36, (H) and the levels**: a doubling machine of check-and-double flows satisfies
(H) on `{b}` exactly when its levels are bounded (Theorem 7.35(1)). -/
theorem CheckAndDouble.satisfiesH_iff_bddAbove (hP : DoublingMachine r E sw)
    (hC : CheckAndDouble r E sw) (b : Symbol) :
    Matchings.SatisfiesH (programme (flowsOn b E)) (· = b) ↔ BddAbove (levels r E sw) :=
  ⟨hP.bddAbove_levels_of_satisfiesH hC.noHalving b,
    fun hb => (hP.satisfiesHeight_of_bddAbove hC.noHalving b hb).satisfiesH⟩

/-- **Corollary 7.36, the bound on `L`**: for a doubling machine of check-and-double flows whose
levels are bounded, `L ≤ 1 + q 2^(n-1)`, with `n = 2^r` and `q` the number of the slots at which
one of its flows has a double. -/
theorem CheckAndDouble.largestLevel_le (hP : DoublingMachine r E sw)
    (hC : CheckAndDouble r E sw) (hb : BddAbove (levels r E sw)) :
    largestLevel r E sw ≤ 1 + (doubleSlots r E sw).card * 2 ^ (2 ^ r - 1) :=
  hP.largestLevel_le_doubleSlots hC.noHalving hb

/-- **A pair slot at the level `L`**: for a doubling machine of check-and-double flows whose
levels are bounded, `a_{T_w(0)}(u) = L` for some word `w`, possibly empty, some flow `f` other
than `S` and some variable `u` of a pair slot of `f` exactly when some vector `T_w(0)` has the
level `L` at the checked slot `e` of a check of a flow other than `S`. -/
theorem CheckAndDouble.exists_pieceLevel_eq_iff
    (hC : CheckAndDouble r E sw) (hb : BddAbove (levels r E sw)) :
    (∃ (w : List ι) (i : ι), i ≠ sw ∧ ∃ s x, s < 2 ^ r ∧ pairBit (slotAt r (E i).1 s) = 1 ∧
      ¬ Term.Absent x (slotAt r (E i).1 s) ∧
        pieceLevel r (E i).1 (wordLevels r E sw w fun _ => 0) x = largestLevel r E sw) ↔
      ∃ (w : List ι) (i : ι), i ≠ sw ∧ ∃ c e o y y', IsCheck r (E i) c e o y y' ∧
        wordLevels r E sw w (fun _ => 0) e = largestLevel r E sw := by
  have hk : ∀ (w : List ι) s, s < 2 ^ r →
      wordLevels r E sw w (fun _ => 0) s ≤ largestLevel r E sw :=
    fun w s hs => (isGreatest_largestLevel hb).2 ⟨w, s, hs, rfl⟩
  constructor
  · rintro ⟨w, i, hi, s, x, hs, hp, hx, hxL⟩
    obtain ⟨m, c, e, o, y, y', h⟩ := hC i hi
    obtain ⟨j, rfl⟩ := h.exists_c_eq hs hp
    have hc := h.check j
    refine ⟨w, i, hi, c j, e j, o j, y j, y' j, hc, ?_⟩
    have ho := hk (w ++ [i]) (o j) hc.o_lt
    rw [wordLevels_concat, letterLevels_of_ne hi, flowLevels_double hc.double] at ho
    rcases hc.not_absent_iff.mp hx with rfl | rfl
    · by_cases hkc : wordLevels r E sw w (fun _ => 0) (c j) = 0
      · have h1 := h.pieceLevel_y_le j (k := wordLevels r E sw w fun _ => 0) hkc
        have h2 := hk w (e j) hc.e_lt
        omega
      · have hl : SlotLinked r (E i).1 (KeptSlot r (E i).1 (wordLevels r E sw w fun _ => 0))
            (y j) (y' j) := hc.slotLinked (Or.inr hkc)
        have := pieceLevel_eq_of_slotJoined (Relation.EqvGen.rel _ _ hl)
        omega
    · omega
  · rintro ⟨w, i, hi, c, e, o, y, y', hc, he⟩
    refine ⟨w, i, hi, c, y, hc.c_lt, ?_, hc.not_absent_iff.mpr (Or.inl rfl),
      le_antisymm (pieceLevel_le (hk w) y) ?_⟩
    · rcases hc.pair with h' | h' <;> rw [h'] <;> rfl
    · rw [← he]
      exact hc.le_pieceLevel_y _

/-- **Corollary 7.36, the least `d`, when a checked slot has the level `L`**: for a doubling
machine of check-and-double flows whose levels are bounded, if some vector `T_w(0)` has the level
`L` at the checked slot `e` of a check of a flow other than `S`, the least `d` such that it
satisfies `H_d` on `{b}` is `r + L + 1`. -/
theorem CheckAndDouble.isLeast_of_checked (hP : DoublingMachine r E sw)
    (hC : CheckAndDouble r E sw) (b : Symbol) (hb : BddAbove (levels r E sw))
    (h : ∃ (w : List ι) (i : ι), i ≠ sw ∧ ∃ c e o y y', IsCheck r (E i) c e o y y' ∧
      wordLevels r E sw w (fun _ => 0) e = largestLevel r E sw) :
    IsLeast {d | Matchings.SatisfiesHeight (programme (flowsOn b E)) (· = b) d}
      (r + largestLevel r E sw + 1) :=
  hP.isLeast_of_pieceLevel_eq hC.noHalving b hb ((hC.exists_pieceLevel_eq_iff hb).mpr h)

/-- **Corollary 7.36, the least `d`, otherwise**: for a doubling machine of check-and-double flows
whose levels are bounded, if no vector `T_w(0)` has the level `L` at the checked slot of a check
of a flow other than `S`, the least `d` such that it satisfies `H_d` on `{b}` is `r + L`. -/
theorem CheckAndDouble.isLeast_of_not_checked (hP : DoublingMachine r E sw)
    (hC : CheckAndDouble r E sw) (b : Symbol) (hb : BddAbove (levels r E sw))
    (h : ∀ (w : List ι) (i : ι), i ≠ sw → ∀ c e o y y', IsCheck r (E i) c e o y y' →
      wordLevels r E sw w (fun _ => 0) e ≠ largestLevel r E sw) :
    IsLeast {d | Matchings.SatisfiesHeight (programme (flowsOn b E)) (· = b) d}
      (r + largestLevel r E sw) :=
  hP.isLeast_of_pieceLevel_ne hC.noHalving b hb fun w i hi s x hs hp hx hL => by
    obtain ⟨w', i', hi', c, e, o, y, y', hc, he⟩ :=
      (hC.exists_pieceLevel_eq_iff hb).mp ⟨w, i, hi, s, x, hs, hp, hx, hL⟩
    exact h w' i' hi' c e o y y' hc he

/-- **Corollary 7.36, `H_{r + q 2^(n-1) + 2}`**: a doubling machine of check-and-double flows
whose levels are bounded satisfies `H_d` on `{b}` at `d = r + q 2^(n-1) + 2`. -/
theorem CheckAndDouble.satisfiesHeight (hP : DoublingMachine r E sw)
    (hC : CheckAndDouble r E sw) (b : Symbol) (hb : BddAbove (levels r E sw)) :
    Matchings.SatisfiesHeight (programme (flowsOn b E)) (· = b)
      (r + (doubleSlots r E sw).card * 2 ^ (2 ^ r - 1) + 2) :=
  hP.satisfiesHeight_doubleSlots hC.noHalving b hb

/-- **Corollary 7.36, levels at most `1`**: a doubling machine of check-and-double flows whose
levels are at most `1` satisfies (H) on `{b}`. -/
theorem CheckAndDouble.satisfiesH_of_le_one (hP : DoublingMachine r E sw)
    (hC : CheckAndDouble r E sw) (b : Symbol) (h : ∀ ℓ ∈ levels r E sw, ℓ ≤ 1) :
    Matchings.SatisfiesH (programme (flowsOn b E)) (· = b) :=
  (hC.satisfiesH_iff_bddAbove hP b).mpr ⟨1, h⟩

end Corollary

end GradedFlows
end Contraction
