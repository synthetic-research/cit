import TranscendentalSyntax.Interactions.Interaction

/-!
# Reading slots back

Instance `n` of an interaction renames its variable `x` to `slot n x = 2 ^ n * (2 * x + 1)`.
Every positive number is the slot of exactly one instance and variable, and `0` is no slot.
`unslot` reads the instance and the variable back (`unslot_slot`). With it, a map `f` of instance
numbers renames the variables of an interaction: `renameSlots f` sends `slot n x` to
`slot (f n) x` (`renameSlots_slot`). Isomorphisms rename variables this way.

No source statement is proved here.
-/

namespace TranscendentalSyntax

/-- The instance and the variable of a slot: `unslot (slot n x) = some (n, x)`, and `unslot 0`
is `none`. -/
def unslot (v : Nat) : Option (Nat × Nat) :=
  if h : v = 0 then none
  else if v % 2 = 1 then some (0, v / 2)
  else (unslot (v / 2)).map fun p => (p.1 + 1, p.2)
termination_by v
decreasing_by omega

theorem slot_pos (n x : Nat) : 0 < slot n x :=
  Nat.mul_pos (Nat.two_pow_pos n) (Nat.succ_pos _)

theorem slot_succ (n x : Nat) : slot (n + 1) x = 2 * slot n x := by
  simp only [slot, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]

@[simp] theorem unslot_slot (n x : Nat) : unslot (slot n x) = some (n, x) := by
  induction n with
  | zero =>
      have h : slot 0 x = 2 * x + 1 := by simp [slot]
      have h₁ : (2 * x + 1) % 2 = 1 := by omega
      have h₂ : (2 * x + 1) / 2 = x := by omega
      rw [h, unslot]
      simp [h₁, h₂]
  | succ n ih =>
      have hpos := slot_pos n x
      have h₁ : ¬ 2 * slot n x = 0 := by omega
      have h₃ : 2 * slot n x / 2 = slot n x := by omega
      rw [slot_succ, unslot]
      simp [h₁, h₃, ih]

/-- Rename the variables of an interaction along a map `f` of instance numbers: `slot n x`
becomes `slot (f n) x`, and `0` stays. -/
def renameSlots (f : Nat → Nat) (v : Nat) : Nat :=
  match unslot v with
  | some (n, x) => slot (f n) x
  | none => v

@[simp] theorem renameSlots_slot (f : Nat → Nat) (n x : Nat) :
    renameSlots f (slot n x) = slot (f n) x := by
  simp [renameSlots]

end TranscendentalSyntax
