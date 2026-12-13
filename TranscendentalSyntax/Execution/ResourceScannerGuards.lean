import TranscendentalSyntax.Execution.ResourceScannerConservation

/-!
# Disjoint scanner guards

The public port and the record's phase/depth tag determine a rule
except at a nonroot return, where the top context frame distinguishes
left from right. The guard does not inspect any leaf payload.
-/
namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceInteraction

inductive Rule where
  | dl : Nat → Rule
  | ul : Nat → Rule
  | dr : Nat → Rule
  | ur : Nat → Rule
  | leaf | entry | exit
  deriving DecidableEq

def Rule.flow (D : Nat) : Rule → Flow Sym
  | .dl i => downL D i
  | .ul i => upL D i
  | .dr i => downR D i
  | .ur i => upR D i
  | .leaf => ResourceScanner.leaf D
  | .entry => ResourceScanner.entry D
  | .exit => ResourceScanner.exit D

def Rule.valid (D : Nat) : Rule → Prop
  | .dl i | .ul i | .dr i | .ur i => i < D
  | _ => True

abbrev Guard := Sym × Phase × Nat × Option Sym

def Rule.key (D : Nat) : Rule → Guard
  | .dl i => (.p,.enter,i,none)
  | .ul i => (.p,.done,i+1,some .left)
  | .dr i => (.p,.turn,i,none)
  | .ur i => (.p,.done,i+1,some .right)
  | .leaf => (.p,.enter,D,none)
  | .entry => (.a,.enter,0,none)
  | .exit => (.p,.done,0,some .stop)

theorem source_rule (D : Nat) (f : Flow Sym) (hf : f ∈ source D) :
    ∃ r : Rule, r.valid D ∧ r.flow D = f := by
  rw [source,List.mem_append] at hf
  rcases hf with hf | hf
  · obtain ⟨i,hi,hf⟩ := List.mem_flatMap.mp hf
    have hi' := List.mem_range.mp hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨.dl i,hi',rfl⟩
    · exact ⟨.ul i,hi',rfl⟩
    · exact ⟨.dr i,hi',rfl⟩
    · exact ⟨.ur i,hi',rfl⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨.leaf,trivial,rfl⟩
    · exact ⟨.entry,trivial,rfl⟩
    · exact ⟨.exit,trivial,rfl⟩

theorem Rule.key_injective (D : Nat) (r s : Rule)
    (hr : r.valid D) (hs : s.valid D) (he : r.key D = s.key D) : r = s := by
  cases r <;> cases s <;> simp_all [Rule.key,Rule.valid]

def unpad : Nat → T → T
  | 0,t => t
  | n+1,.pair _ t => unpad n t
  | _+1,t => t

@[simp] theorem unpad_pad (n : Nat) (t : T) : unpad n (padN n t) = t := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def contextHead : T → Option Sym
  | .pair (.symbol s) _ => some s
  | .symbol s => some s
  | _ => none

def contextKey : Phase → T → Option Sym
  | .done,t => contextHead t
  | _,_ => none

def guard (D : Nat) (port : Sym) (t : T) : Option Guard :=
  match t with
  | .pair (.symbol (.tag q i)) (.pair _ (.pair _ C)) =>
    some (port,q,i,contextKey q (unpad (2*D-2*i) C))
  | _ => none

theorem guard_record (D i : Nat) (port : Sym) (q : Phase) (F C : T) :
    guard D port (record D i q F C) = some (port,q,i,contextKey q C) := by
  simp only [guard,record,unpad_pad]

theorem rule_step_guard (D : Nat) (r : Rule) (x y : T)
    (h : Step (r.flow D) x y) :
    guard D (r.flow D).input x = some (r.key D) := by
  cases r with
  | dl i =>
    obtain ⟨X,Y,Z,rfl,_⟩ := (downL_step D i x y).mp h
    exact guard_record D i .p .enter _ _
  | ul i =>
    obtain ⟨X,Y,Z,rfl,_⟩ := (upL_step D i x y).mp h
    exact guard_record D (i+1) .p .done _ _
  | dr i =>
    obtain ⟨X,Y,Z,rfl,_⟩ := (downR_step D i x y).mp h
    exact guard_record D i .p .turn _ _
  | ur i =>
    obtain ⟨X,Y,Z,rfl,_⟩ := (upR_step D i x y).mp h
    exact guard_record D (i+1) .p .done _ _
  | leaf =>
    obtain ⟨F,C,rfl,_⟩ := (leaf_step D x y).mp h
    exact guard_record D D .p .enter _ _
  | entry =>
    obtain ⟨F,rfl,_⟩ := (entry_step D x y).mp h
    exact guard_record D 0 .a .enter _ _
  | exit =>
    obtain ⟨F,rfl,_⟩ := (exit_step D x y).mp h
    exact guard_record D 0 .p .done _ _

/-- A matching guard identifies the sole possible next rule, even
when the focus is malformed and that rule has no realization. -/
theorem forced_rule (D : Nat) (r : Rule) (hr : r.valid D)
    (f : Flow Sym) (hf : f ∈ source D) (x y : T)
    (hs : Step f x y) (hg : guard D f.input x = some (r.key D)) :
    f = r.flow D := by
  obtain ⟨s,hvalid,rfl⟩ := source_rule D f hf
  have hk := rule_step_guard D s x y hs
  have he := Rule.key_injective D s r hvalid hr (Option.some.inj (hk.symm.trans hg))
  rw [he]

theorem source_no_b (D : Nat) (f : Flow Sym) (hf : f ∈ source D) : f.input ≠ .b := by
  obtain ⟨r,_,rfl⟩ := source_rule D f hf
  cases r <;> intro he <;> cases he

end ResourceScanner
end TranscendentalSyntax
