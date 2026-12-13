import TranscendentalSyntax.Execution.ResourceSplitIntrinsic

/-!
# A decreasing potential for arbitrary scanner states

The continuation cost is computed from the actual context frames,
not from an assumed well-formed initial state. Malformed inherited
contexts may block execution, but do not invalidate strict descent
on a matched navigation rule.
-/
namespace TranscendentalSyntax
namespace ResourceScanner
namespace Split

open ResourceInteraction

def cost : Nat → Nat
  | 0 => 1
  | h+1 => 2 * cost h + 4

def remaining (D i : Nat) : Phase → Nat
  | .enter => cost (D-i)
  | .turn => cost (D-i-1)+2
  | .done => 0

def continuation (D : Nat) : Nat → T → Nat
  | 0,_ => 0
  | i+1,.pair (.symbol .left) (.pair Z _) => 1 + remaining D i .turn + continuation D i Z
  | i+1,.pair (.symbol .right) (.pair Z _) => 1 + continuation D i Z
  | _+1,_ => 0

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

theorem original_descent (D : Nat) (f : Flow Sym) (hf : f ∈ source D)
    (hin : f.input = .p) (hout : f.output = .p) (x y : T)
    (hs : Step f x y) : potential D y < potential D x := by
  obtain ⟨r,hr,rfl⟩ := source_rule D f hf
  cases r with
  | dl i =>
    obtain ⟨X,Y,Z,rfl,rfl⟩ := (downL_step D i x y).mp hs
    rw [potential_record,potential_record,remaining_enter D i hr]
    change remaining D (i+1) .enter + (1 + remaining D i .turn + continuation D i Z) <
      2 * remaining D (i+1) .enter + 4 + continuation D i Z
    rw [remaining_turn]
    omega
  | ul i =>
    obtain ⟨X,Y,Z,rfl,rfl⟩ := (upL_step D i x y).mp hs
    rw [potential_record,potential_record]
    change remaining D i .turn + continuation D i Z <
      0 + (1 + remaining D i .turn + continuation D i Z)
    omega
  | dr i =>
    obtain ⟨X,Y,Z,rfl,rfl⟩ := (downR_step D i x y).mp hs
    rw [potential_record,potential_record,remaining_turn]
    change remaining D (i+1) .enter + (1 + continuation D i Z) <
      remaining D (i+1) .enter + 2 + continuation D i Z
    omega
  | ur i =>
    obtain ⟨X,Y,Z,rfl,rfl⟩ := (upR_step D i x y).mp hs
    rw [potential_record,potential_record]
    change 0 + continuation D i Z < 0 + (1 + continuation D i Z)
    omega
  | leaf =>
    obtain ⟨X,C,rfl,rfl⟩ := (leaf_step D x y).mp hs
    rw [potential_record,potential_record]
    simp [remaining,cost]
  | entry => cases hin
  | exit => cases hout

def splitPotential (D : Nat) (port : Sym) (t : T) : Nat :=
  2 * potential D t + if port = .p then 1 else 0

theorem hidden_descent (D : Nat) (f : Flow Sym) (hf : f ∈ combined D)
    (hin : selected f.input) (hout : selected f.output) (x y : T)
    (hs : Step f x y) :
    splitPotential D f.output y < splitPotential D f.input x := by
  rw [combined,List.mem_append] at hf
  rcases hf with hf | hf
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    obtain ⟨hg,ho⟩ := List.mem_filter.mp hg
    have hp : g.output = .p := of_decide_eq_true ho
    rcases source_input_cases D g hg with ha | hi
    · have he := source_input_a D g hg ha
      subst g
      change selected .a at hin
      rcases hin with h | h <;> cases h
    · obtain ⟨h₁,h₂⟩ := split_hidden g hi hp
      have hd := original_descent D g hg hi hp x y ((split_step g x y).mp hs)
      unfold splitPotential
      rw [h₁,h₂]
      change 2 * potential D y + 1 < 2 * potential D x + 0
      omega
  · simp only [G,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · have he := (wire_step x y).mp hs
      subst y
      change 2 * potential D x + 0 < 2 * potential D x + 1
      omega
    · change selected .b at hout
      rcases hout with h | h <;> cases h

end Split
end ResourceScanner
end TranscendentalSyntax
