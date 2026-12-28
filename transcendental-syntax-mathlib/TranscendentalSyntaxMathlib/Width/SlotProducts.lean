import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.List.Rotate
import TranscendentalSyntax.Ground.Basis
import TranscendentalSyntax.Interactions.Slots

/-!
# Slot products: flows side by side

Paper IV (Resources), Section 7.9 ("Two positions per index"), the notation before Theorem 7.20
"Two clauses suffice" (RES-131), with `k = n + 1` slots, numbered `0, …, n`:

* **Tuples** (`slotTuple`): `(u_0, …, u_n) := (u_0, (u_1, …, u_n))`, with `(u_0) := u_0`, with no
  designated last symbol, unlike `tuple` (`Width/SharedValues.lean`). Substitution acts slot by
  slot (`subst_slotTuple`), a tuple determines its terms (`slotTuple_injective`), and each term
  lies at depth at most `n` (`height_slotTuple_le`).
* **Products** (`slotProduct`): `F_0 × ⋯ × F_n := [(u_0, …, u_n), (u'_0, …, u'_n)]` for the flows
  `F_l = [u_l, u'_l]`, renamed apart, the variable `x` of slot `l` renamed to `slot l x`, as for
  the instances of an interaction. Its instances are the pairs of tuples whose slots are instances
  of the factors (`instance_slotProduct_iff`): the substitutions of the slots glue into one
  (`glueSlots`, `subst_glueSlots`).
* **The rotation** (`rotationFlow`): `C_k := [(y_0, …, y_n), (y_1, …, y_n, y_0)]`, for the
  variables `y_l` numbered `l`, its right tuple being its left one rotated by one (`ofFn_add_one`,
  Mathlib's `List.rotate`). Its instances are the pairs `((x_0, …, x_n), (x_1, …, x_n, x_0))`
  (`instance_rotationFlow_iff`), so every tuple is an instance of each of its two arguments
  (`instance_rotationFlow_fst`, `instance_rotationFlow_snd`). The older `C_k` of Lemma 7.22
  "Shared values" (RES-141), on tuples that end in a designated symbol `nil` (`instance_rotation`,
  `rotationPath` and `rotationPower` of `Width/SharedValues.lean`, `optRealizes_rotationPower` of
  `Width/ClosingRotation.lean`), is not reused, as the printed tuples of Theorem 7.20 have no
  `nil`.

Readings: the paper numbers the slots `1, …, k`, here `0, …, n`, with `k = n + 1`; "renamed
apart" is read with the renaming `slot l` of slot `l`. These are the slots of a product, which
"runs them side by side, in `k` slots"; the slots of the terms of Section 7.10
(`Width/SlotForms.lean`) are another notion.

Uses, from the core: `Term` with `var`, `pair`, `subst`, `rename`, `subst_var`, `subst_pair`,
`subst_rename`, `pair.inj` and `pair.injEq`; `GroundBasis.Instance`; `slot`, `unslot` and
`unslot_slot`; `ProtectedFork.height`. From Mathlib: `Fin.val_one'`, `List.rotate` with
`getElem_rotate` and `length_rotate`, `add_sub_cancel_right`. From Lean's library, besides the
rules of equality and of the connectives: `Fin.cases`, `Fin.succ`, `Fin.isLt`, `Fin.ext`,
`Fin.val_add`, `Fin.fin_one_eq_zero`, `dite_eq_left`, `List.ofFn` with `getElem_ofFn` and
`length_ofFn`, `List.ext_getElem`, `Nat.add_mod_mod`, `Nat.max_le`, `Nat.le_trans` and
`Nat.le_add_right`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax GroundBasis ProtectedFork

universe u v
variable {Symbol : Type u}

/-! ## Tuples -/

/-- **The tuple** `(u_0, …, u_n) := (u_0, (u_1, …, u_n))`, with `(u_0) := u_0` (Paper IV,
Section 7.9, before Theorem 7.20, there `(u_1, …, u_k)` with `k = n + 1`). -/
def slotTuple : {n : Nat} → (Fin (n + 1) → Term Symbol) → Term Symbol
  | 0, u => u 0
  | _ + 1, u => .pair (u 0) (slotTuple fun l => u l.succ)

/-- **Substitution acts on a tuple slot by slot.** -/
theorem subst_slotTuple (ρ : Nat → Term Symbol) :
    ∀ {n : Nat} (u : Fin (n + 1) → Term Symbol),
      (slotTuple u).subst ρ = slotTuple fun l => (u l).subst ρ
  | 0, _ => rfl
  | _ + 1, u => by
    show Term.pair ((u 0).subst ρ) ((slotTuple fun l => u l.succ).subst ρ) = _
    rw [subst_slotTuple ρ (fun l => u l.succ)]
    rfl

/-- **A tuple determines its terms.** -/
theorem slotTuple_injective :
    ∀ {n : Nat} {u v : Fin (n + 1) → Term Symbol}, slotTuple u = slotTuple v → u = v
  | 0, _, _, h => funext fun l => by
    rw [Fin.fin_one_eq_zero l]
    exact h
  | _ + 1, u, v, h => by
    obtain ⟨h₀, h₁⟩ := Term.pair.inj h
    have h' := slotTuple_injective h₁
    funext l
    refine Fin.cases h₀ (fun l => ?_) l
    exact congrFun h' l

/-- **Each term of a tuple lies at depth at most `n`**: the height of `(u_0, …, u_n)` is at most
`n` more than a bound on the heights of the `u_l`. -/
theorem height_slotTuple_le {H : Nat} :
    ∀ {n : Nat} {u : Fin (n + 1) → Term Symbol}, (∀ l, height (u l) ≤ H) →
      height (slotTuple u) ≤ H + n
  | 0, _, h => h 0
  | n + 1, u, h => by
    have h₁ : height (slotTuple fun l => u l.succ) ≤ H + n :=
      height_slotTuple_le fun l => h l.succ
    have h₂ : max (height (u 0)) (height (slotTuple fun l => u l.succ)) ≤ H + n :=
      Nat.max_le.mpr ⟨Nat.le_trans (h 0) (Nat.le_add_right H n), h₁⟩
    show 1 + max (height (u 0)) (height (slotTuple fun l => u l.succ)) ≤ H + (n + 1)
    omega

/-! ## Products -/

/-- **A family on the slots read at a number**: its value at the slot numbered `v`, and the
variable `v` at a number `v > n`. -/
def atSlot {n : Nat} (x : Fin (n + 1) → Term Symbol) (v : Nat) : Term Symbol :=
  if h : v < n + 1 then x ⟨v, h⟩ else .var v

/-- At the number of a slot, a family read at numbers takes its value at that slot. -/
theorem atSlot_val {n : Nat} (x : Fin (n + 1) → Term Symbol) (l : Fin (n + 1)) :
    atSlot x l = x l :=
  dite_eq_left l.isLt

/-- **The substitutions of the slots glued into one**: the variable `slot l x` goes to `ρ l x`
when `l ≤ n`, and to the variable `l` when `l > n`; `0`, the only number that is no slot, stays a
variable. Only the slots `l ≤ n` occur in a product. -/
def glueSlots {n : Nat} (ρ : Fin (n + 1) → Nat → Term Symbol) (v : Nat) : Term Symbol :=
  match unslot v with
  | some (l, x) => atSlot (fun l' => ρ l' x) l
  | none => .var v

/-- The glued substitution sends the variable `slot l x` to `ρ l x`. -/
theorem glueSlots_slot {n : Nat} (ρ : Fin (n + 1) → Nat → Term Symbol) (l : Fin (n + 1))
    (x : Nat) : glueSlots ρ (slot l x) = ρ l x := by
  simp only [glueSlots, unslot_slot, atSlot_val]

/-- On a term renamed into slot `l`, the glued substitution acts as that of slot `l`. -/
theorem subst_glueSlots {n : Nat} (ρ : Fin (n + 1) → Nat → Term Symbol) (l : Fin (n + 1))
    (t : Term Symbol) : (t.rename (slot l)).subst (glueSlots ρ) = t.subst (ρ l) := by
  rw [Term.subst_rename]
  exact congrArg (fun σ => t.subst σ) (funext fun x => glueSlots_slot ρ l x)

/-- **The product** `F_0 × ⋯ × F_n` of the flows `F_l = [u_l, u'_l]` (Paper IV, Section 7.9,
before Theorem 7.20, there `F_1 × ⋯ × F_k`): `[(u_0, …, u_n), (u'_0, …, u'_n)]`, the variables
of slot `l` renamed apart by `slot l`. It runs the flows side by side, in `n + 1` slots. -/
def slotProduct {n : Nat} (F : Fin (n + 1) → Term Symbol × Term Symbol) :
    Term Symbol × Term Symbol :=
  (slotTuple fun l => (F l).1.rename (slot l), slotTuple fun l => (F l).2.rename (slot l))

/-- **The instances of a product are the pairs of tuples whose slots are instances of the
factors.** -/
theorem instance_slotProduct_iff {n : Nat} {F : Fin (n + 1) → Term Symbol × Term Symbol}
    {X Y : Term Symbol} :
    Instance (.pair X Y) (.pair (slotProduct F).1 (slotProduct F).2) ↔
      ∃ x y : Fin (n + 1) → Term Symbol, X = slotTuple x ∧ Y = slotTuple y ∧
        ∀ l, Instance (.pair (x l) (y l)) (.pair (F l).1 (F l).2) := by
  constructor
  · rintro ⟨ρ, hρ⟩
    simp only [slotProduct, Term.subst_pair, subst_slotTuple, Term.pair.injEq] at hρ
    refine ⟨_, _, hρ.1.symm, hρ.2.symm, fun l => ⟨fun x => ρ (slot l x), ?_⟩⟩
    simp only [Term.subst_pair, Term.subst_rename]
  · rintro ⟨x, y, rfl, rfl, h⟩
    choose σ hσ using h
    simp only [Term.subst_pair, Term.pair.injEq] at hσ
    refine ⟨glueSlots σ, ?_⟩
    simp only [slotProduct, Term.subst_pair, subst_slotTuple, subst_glueSlots]
    rw [funext fun l => (hσ l).1, funext fun l => (hσ l).2]

/-- Instances of the terms `t_l` form an instance of the tuple of the `t_l` renamed into their
slots. -/
theorem instance_slotTuple_rename {n : Nat} {x t : Fin (n + 1) → Term Symbol}
    (h : ∀ l, Instance (x l) (t l)) :
    Instance (slotTuple x) (slotTuple fun l => (t l).rename (slot l)) := by
  choose σ hσ using h
  refine ⟨glueSlots σ, ?_⟩
  rw [subst_slotTuple]
  exact congrArg slotTuple (funext fun l => (subst_glueSlots σ l (t l)).trans (hσ l))

/-- An instance of a tuple is a tuple. -/
theorem exists_slotTuple_of_instance {n : Nat} {X : Term Symbol} {u : Fin (n + 1) → Term Symbol}
    (h : Instance X (slotTuple u)) : ∃ x : Fin (n + 1) → Term Symbol, X = slotTuple x := by
  obtain ⟨ρ, hρ⟩ := h
  exact ⟨_, hρ.symm.trans (subst_slotTuple ρ u)⟩

/-! ## The rotation -/

/-- **The rotation** `C_k` (Paper IV, Section 7.9, before Theorem 7.20), with `k = n + 1`:
`[(y_0, y_1, …, y_n), (y_1, …, y_n, y_0)]`, for the variables `y_l` numbered `l`. It moves the
content of each slot to the slot before it, and of the first slot to the last. -/
def rotationFlow (n : Nat) : Term Symbol × Term Symbol :=
  (slotTuple fun l : Fin (n + 1) => .var l, slotTuple fun l : Fin (n + 1) => .var ↑(l + 1))

/-- The terms of the right tuple of the rotation are those of its left one rotated by one, with
Mathlib's `List.rotate`. -/
theorem ofFn_add_one {α : Type v} {n : Nat} (u : Fin (n + 1) → α) :
    List.ofFn (fun l => u (l + 1)) = (List.ofFn u).rotate 1 := by
  refine List.ext_getElem (by simp only [List.length_ofFn, List.length_rotate]) fun i _ _ => ?_
  simp only [List.getElem_ofFn, List.getElem_rotate, List.length_ofFn]
  congr 1
  refine Fin.ext ?_
  simp only [Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- **The instances of the rotation** are the pairs `((x_0, …, x_n), (x_1, …, x_n, x_0))`. -/
theorem instance_rotationFlow_iff {n : Nat} {X Y : Term Symbol} :
    Instance (.pair X Y) (.pair (rotationFlow n).1 (rotationFlow n).2) ↔
      ∃ x : Fin (n + 1) → Term Symbol, X = slotTuple x ∧ Y = slotTuple fun l => x (l + 1) := by
  constructor
  · rintro ⟨ρ, hρ⟩
    simp only [rotationFlow, Term.subst_pair, subst_slotTuple, Term.subst_var,
      Term.pair.injEq] at hρ
    exact ⟨fun l => ρ l, hρ.1.symm, hρ.2.symm⟩
  · rintro ⟨x, rfl, rfl⟩
    refine ⟨atSlot x, ?_⟩
    simp only [rotationFlow, Term.subst_pair, subst_slotTuple, Term.subst_var, atSlot_val]

/-- Every tuple is an instance of the left argument of the rotation. -/
theorem instance_rotationFlow_fst {n : Nat} (x : Fin (n + 1) → Term Symbol) :
    Instance (slotTuple x) (rotationFlow n).1 := by
  obtain ⟨ρ, hρ⟩ := (instance_rotationFlow_iff (X := slotTuple x)
    (Y := slotTuple fun l => x (l + 1))).mpr ⟨x, rfl, rfl⟩
  rw [Term.subst_pair] at hρ
  exact ⟨ρ, (Term.pair.inj hρ).1⟩

/-- Every tuple is an instance of the right argument of the rotation. -/
theorem instance_rotationFlow_snd {n : Nat} (x : Fin (n + 1) → Term Symbol) :
    Instance (slotTuple x) (rotationFlow n).2 := by
  obtain ⟨ρ, hρ⟩ := (instance_rotationFlow_iff (X := slotTuple fun l => x (l - 1))
    (Y := slotTuple x)).mpr ⟨fun l => x (l - 1), rfl, by simp only [add_sub_cancel_right]⟩
  rw [Term.subst_pair] at hρ
  exact ⟨ρ, (Term.pair.inj hρ).2⟩

end Matchings
end Contraction
