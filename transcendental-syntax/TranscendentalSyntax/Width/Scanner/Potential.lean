import TranscendentalSyntax.Width.Scanner.Guards

/-!
# A potential that every step of the scanner lowers by one

Paper IV, proof of Theorem 3.3 (*The scanner*, RES-013), paragraph "No run
returns to its first term". The walk cost `cost h` is the paper's
`κ_h = 5 · 2^h - 4` (`cost_eq`), with `κ_0 = 1` and `κ_{h+1} = 2κ_h + 4`.
The pending work `continuation D i C` of a context `C` at the level `i` is
the paper's `pend_i(C)`, read from the frames of the context; and the
potential of a record adds its own work, `remaining D i q`, to the pending
work of its context: `pot(enter_i(T, C)) = κ_{D-i} + pend_i(C)`,
`pot(turn_i(T, C)) = κ_{D-i-1} + 2 + pend_i(C)` and
`pot(done_i(T, C)) = pend_i(C)`.

Every step of a flow down, up or leaf lowers the potential by exactly one,
whatever the terms in it (`potential_step`): the contexts need not be well
formed, and the terms need not be ground.
-/
namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceInteraction

/-- The number of steps of the walk below a record whose current subtree is
full to the depth `h`: the paper's `κ_h`. -/
def cost : Nat → Nat
  | 0 => 1
  | h+1 => 2 * cost h + 4

/-- The paper's closed form `κ_h = 5 · 2^h - 4`. -/
theorem cost_eq (h : Nat) : cost h + 4 = 5 * 2^h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [cost, Nat.pow_succ]
    omega

/-- The work that a record at the level `i` with the phase `q` still has to
do below itself. -/
def remaining (D i : Nat) : Phase → Nat
  | .enter => cost (D-i)
  | .turn => cost (D-i-1)+2
  | .done => 0

/-- The pending work of a context at the level `i`, read from its frames:
the paper's `pend_i`. -/
def continuation (D : Nat) : Nat → T → Nat
  | 0,_ => 0
  | i+1,.pair (.symbol .left) (.pair Z _) => 1 + remaining D i .turn + continuation D i Z
  | i+1,.pair (.symbol .right) (.pair Z _) => 1 + continuation D i Z
  | _+1,_ => 0

/-- The potential of a term: for a record, its own work and the pending work
of its context; `0` for every other term. -/
def potential (D : Nat) : T → Nat
  | .pair (.symbol (.tag phase i)) (.pair _ (.pair _ C)) =>
    remaining D i phase + continuation D i (unpad (2*D-2*i) C)
  | _ => 0

theorem potential_record (D i : Nat) (phase : Phase) (X C : T) :
    potential D (record D i phase X C) = remaining D i phase + continuation D i C := by
  simp only [potential,record,unpad_pad]

theorem remaining_enter (D i : Nat) (hi : i < D) :
    remaining D i .enter = 2 * remaining D (i+1) .enter + 4 := by
  unfold remaining
  rw [show D-i = (D-(i+1))+1 by omega,cost]

theorem remaining_turn (D i : Nat) :
    remaining D i .turn = remaining D (i+1) .enter + 2 := by
  unfold remaining
  rw [show D-i-1 = D-(i+1) by omega]

/-- **Every step lowers the potential by exactly one** (Paper IV, proof of
Theorem 3.3): a step of a flow down, up or leaf, between any two terms. -/
theorem potential_step (D : Nat) (f : Flow Sym) (hf : f ∈ source D)
    (hin : f.input = .p) (hout : f.output = .p) (x y : T)
    (hs : Step f x y) : potential D y + 1 = potential D x := by
  obtain ⟨r,hr,rfl⟩ := source_rule D f hf
  cases r with
  | dl i =>
    obtain ⟨X,Y,Z,rfl,rfl⟩ := (downL_step D i x y).mp hs
    rw [potential_record,potential_record,remaining_enter D i hr]
    change remaining D (i+1) .enter + (1 + remaining D i .turn + continuation D i Z) + 1 =
      2 * remaining D (i+1) .enter + 4 + continuation D i Z
    rw [remaining_turn]
    omega
  | ul i =>
    obtain ⟨X,Y,Z,rfl,rfl⟩ := (upL_step D i x y).mp hs
    rw [potential_record,potential_record]
    change remaining D i .turn + continuation D i Z + 1 =
      0 + (1 + remaining D i .turn + continuation D i Z)
    omega
  | dr i =>
    obtain ⟨X,Y,Z,rfl,rfl⟩ := (downR_step D i x y).mp hs
    rw [potential_record,potential_record,remaining_turn]
    change remaining D (i+1) .enter + (1 + continuation D i Z) + 1 =
      remaining D (i+1) .enter + 2 + continuation D i Z
    omega
  | ur i =>
    obtain ⟨X,Y,Z,rfl,rfl⟩ := (upR_step D i x y).mp hs
    rw [potential_record,potential_record]
    change 0 + continuation D i Z + 1 = 0 + (1 + continuation D i Z)
    omega
  | leaf =>
    obtain ⟨X,C,rfl,rfl⟩ := (leaf_step D x y).mp hs
    rw [potential_record,potential_record]
    simp [remaining,cost]
    omega
  | entry => cases hin
  | exit => cases hout

/-- In particular every step lowers the potential strictly. -/
theorem original_descent (D : Nat) (f : Flow Sym) (hf : f ∈ source D)
    (hin : f.input = .p) (hout : f.output = .p) (x y : T)
    (hs : Step f x y) : potential D y < potential D x := by
  have h := potential_step D f hf hin hout x y hs
  omega

end ResourceScanner
end TranscendentalSyntax
