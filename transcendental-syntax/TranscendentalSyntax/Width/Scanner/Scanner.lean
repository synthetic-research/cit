import TranscendentalSyntax.Width.BinaryClauses.Interaction
import TranscendentalSyntax.Width.Chains.PathClosure

/-!
# The scanner

Paper IV (Resources) at e2082f50, Section 3.3: the scanner `σ_D` of
Theorem 3.3 (RES-013). The local scanner rules are actual two-literal
flows. The depth compensation is independent of the phase tags and
ballast. The ballast is Paper IV's
`bl_i = pad^((D - i)(3D + 3i - 1)/2)(pad)`, with
`1 + 3D^2 - D - 3i^2 + i` nodes.
-/
namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceOverlay ResourceClosure ResourceInteraction

inductive Phase where
  | enter | turn | done
  deriving DecidableEq, Repr

/-- The symbols of the scanner: the phase symbols `enter_i`, `turn_i` and
`done_i` (`tag`), the symbols `pad`, `left`, `right` and `stop` of the
arguments, the public symbols `a` and `b`, and the hidden symbol `p`, which
Paper IV writes `e`. The symbol `p'` is the relabelled copy `e'` of `e` that
the split scanner of Proposition 3.8 uses; it occurs in no argument. -/
inductive Sym where
  | tag : Phase → Nat → Sym
  | pad | left | right | stop | a | p | p' | b
  deriving DecidableEq, Repr

abbrev T := Term Sym

def padN : Nat → T → T
  | 0,t => t
  | n+1,t => .pair (.symbol .pad) (padN n t)

def ballast (D i : Nat) : T :=
  padN ((3*D*D+i-(D+3*i*i))/2) (.symbol .pad)

def leftDepth (D i : Nat) : Nat := 3+(2*D+i)
def rightDepth (D i : Nat) : Nat := 3+(2*D-2*i)

def record (D i : Nat) (q : Phase) (F C : T) : T :=
  .pair (.symbol (.tag q i))
    (.pair (ballast D i) (.pair (padN (2*D+i) F) (padN (2*D-2*i) C)))

def frameL (i : Nat) (Y Z : T) : T :=
  .pair (.symbol .left) (.pair Z (padN (3*i+1) Y))

def frameR (i : Nat) (X Z : T) : T :=
  .pair (.symbol .right) (.pair Z (padN (3*i+1) X))

def splitSource (D i : Nat) (q : Phase) : T :=
  record D i q (.pair (.var 0) (.var 1)) (.var 2)

def leftTarget (D i : Nat) (q : Phase) : T :=
  record D (i+1) q (.var 0) (frameL i (.var 1) (.var 2))

def rightTarget (D i : Nat) (q : Phase) : T :=
  record D (i+1) q (.var 1) (frameR i (.var 0) (.var 2))

def downL (D i : Nat) : Flow Sym :=
  ⟨.p,.p,splitSource D i .enter,leftTarget D i .enter⟩
def upL (D i : Nat) : Flow Sym :=
  ⟨.p,.p,leftTarget D i .done,splitSource D i .turn⟩
def downR (D i : Nat) : Flow Sym :=
  ⟨.p,.p,splitSource D i .turn,rightTarget D i .enter⟩
def upR (D i : Nat) : Flow Sym :=
  ⟨.p,.p,rightTarget D i .done,splitSource D i .done⟩
def leaf (D : Nat) : Flow Sym :=
  ⟨.p,.p,record D D .enter (.var 0) (.var 1),record D D .done (.var 0) (.var 1)⟩
def entry (D : Nat) : Flow Sym :=
  ⟨.a,.p,record D 0 .enter (.var 0) (.symbol .stop),
    record D 0 .enter (.var 0) (.symbol .stop)⟩
def exit (D : Nat) : Flow Sym :=
  ⟨.p,.b,record D 0 .done (.var 0) (.symbol .stop),
    record D 0 .done (.var 0) (.symbol .stop)⟩

theorem measure_pad (f : Nat → Nat → Nat) (d n : Nat) (t : T) :
    ResourceClosure.measure f d (padN n t) = ResourceClosure.measure f (d+n) t := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    simp only [padN,ResourceClosure.measure,Nat.zero_add,ih]
    rw [show d+1+n = d+(n+1) by omega]

theorem measure_record (f : Nat → Nat → Nat) (d D i : Nat) (q : Phase) (F C : T) :
    ResourceClosure.measure f d (record D i q F C) =
      ResourceClosure.measure f (d+leftDepth D i) F + ResourceClosure.measure f (d+rightDepth D i) C := by
  simp only [record,ballast,ResourceClosure.measure,measure_pad,Nat.zero_add,leftDepth,rightDepth]
  rw [show d+1+1+1+(2*D+i) = d+(3+(2*D+i)) by omega,
      show d+1+1+1+(2*D-2*i) = d+(3+(2*D-2*i)) by omega]

theorem left_profile (D i : Nat) (hi : i < D) (q q' : Phase) :
    Profile (splitSource D i q) (leftTarget D i q') := by
  intro f
  simp only [splitSource,leftTarget,frameL,measure_record,Nat.zero_add,ResourceClosure.measure,measure_pad]
  have hL : leftDepth D (i+1) = leftDepth D i + 1 := by simp [leftDepth]; omega
  have hR : rightDepth D (i+1)+1+1 = rightDepth D i := by simp [rightDepth]; omega
  have hY : rightDepth D (i+1)+1+1+(3*i+1) = leftDepth D i+1 := by
    simp [rightDepth,leftDepth]; omega
  rw [hY,hR,hL]
  omega

theorem right_profile (D i : Nat) (hi : i < D) (q q' : Phase) :
    Profile (splitSource D i q) (rightTarget D i q') := by
  intro f
  simp only [splitSource,rightTarget,frameR,measure_record,Nat.zero_add,ResourceClosure.measure,measure_pad]
  have hL : leftDepth D (i+1) = leftDepth D i + 1 := by simp [leftDepth]; omega
  have hR : rightDepth D (i+1)+1+1 = rightDepth D i := by simp [rightDepth]; omega
  have hX : rightDepth D (i+1)+1+1+(3*i+1) = leftDepth D i+1 := by
    simp [rightDepth,leftDepth]; omega
  rw [hX,hR,hL]
  omega

theorem split_linear (D i : Nat) (q : Phase) : Linear (splitSource D i q) := by
  apply (linear_iff_count _).mpr
  intro x
  rw [countVar_measure x 0]
  simp only [splitSource,measure_record,ResourceClosure.measure]
  by_cases h₀ : x = 0 <;> by_cases h₁ : x = 1 <;> by_cases h₂ : x = 2 <;>
    simp_all

theorem split_holes (D i : Nat) (q : Phase) : holes (splitSource D i q) = 3 := by
  rw [← measure_ones 0]
  simp [splitSource,measure_record,ResourceClosure.measure]

theorem small_record_linear (D i : Nat) (q : Phase) :
    Linear (record D i q (.var 0) (.var 1)) := by
  apply (linear_iff_count _).mpr
  intro x
  rw [countVar_measure x 0]
  simp only [measure_record,ResourceClosure.measure]
  by_cases h₀ : x = 0 <;> by_cases h₁ : x = 1 <;> simp_all

theorem boundary_linear (D : Nat) (q : Phase) :
    Linear (record D 0 q (.var 0) (.symbol .stop)) := by
  apply (linear_iff_count _).mpr
  intro x
  rw [countVar_measure x 0]
  simp only [measure_record,ResourceClosure.measure]
  split <;> omega

theorem capped_of_profile {a b : T} (h : Profile a b) (ha : Linear a)
    (hc : holes a ≤ 3) : cappedRule 3 a b :=
  ⟨ha,h.linear ha,h,hc,by rw [← h.holes_eq]; exact hc⟩

theorem downL_capped (D i : Nat) (hi : i < D) :
    cappedRule 3 (downL D i).left (downL D i).right := by
  apply capped_of_profile (left_profile D i hi .enter .enter) (split_linear D i .enter)
  rw [split_holes]
  exact Nat.le_refl _

theorem downR_capped (D i : Nat) (hi : i < D) :
    cappedRule 3 (downR D i).left (downR D i).right := by
  apply capped_of_profile (right_profile D i hi .turn .enter) (split_linear D i .turn)
  rw [split_holes]
  exact Nat.le_refl _

theorem capped_reverse {a b : T} (h : cappedRule 3 a b) : cappedRule 3 b a :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.2,h.2.2.2.1⟩

theorem upL_capped (D i : Nat) (hi : i < D) :
    cappedRule 3 (upL D i).left (upL D i).right := by
  apply capped_reverse
  apply capped_of_profile (left_profile D i hi .turn .done) (split_linear D i .turn)
  rw [split_holes]
  exact Nat.le_refl _

theorem upR_capped (D i : Nat) (hi : i < D) :
    cappedRule 3 (upR D i).left (upR D i).right := by
  apply capped_reverse
  apply capped_of_profile (right_profile D i hi .done .done) (split_linear D i .done)
  rw [split_holes]
  exact Nat.le_refl _

theorem leaf_capped (D : Nat) : cappedRule 3 (leaf D).left (leaf D).right := by
  apply capped_of_profile
  · intro f
    simp only [leaf,measure_record]
  · exact small_record_linear D D .enter
  · change holes (record D D .enter (.var 0) (.var 1)) ≤ 3
    rw [← measure_ones 0]
    simp [measure_record,ResourceClosure.measure]

theorem entry_capped (D : Nat) : cappedRule 3 (entry D).left (entry D).right := by
  apply capped_of_profile (fun _ => rfl) (boundary_linear D .enter)
  change holes (record D 0 .enter (.var 0) (.symbol .stop)) ≤ 3
  rw [← measure_ones 0]
  simp [measure_record,ResourceClosure.measure]

theorem exit_capped (D : Nat) : cappedRule 3 (exit D).left (exit D).right := by
  apply capped_of_profile (fun _ => rfl) (boundary_linear D .done)
  change holes (record D 0 .done (.var 0) (.symbol .stop)) ≤ 3
  rw [← measure_ones 0]
  simp [measure_record,ResourceClosure.measure]

/-- The finite source contains four navigation rules per level, one
leaf rule and two boundary rules. -/
def source (D : Nat) : List (Flow Sym) :=
  (List.range D).flatMap (fun i => [downL D i,upL D i,downR D i,upR D i]) ++
    [leaf D,entry D,exit D]

theorem source_length (D : Nat) : (source D).length = 4*D+3 := by
  have h : ∀ l : List Nat,
      (l.flatMap fun i => [downL D i,upL D i,downR D i,upR D i]).length = 4*l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih]; omega
  unfold source
  rw [List.length_append,h,List.length_range]
  rfl

theorem source_capped (D : Nat) (f : Flow Sym) (hf : f ∈ source D) :
    cappedRule 3 f.left f.right := by
  rw [source,List.mem_append] at hf
  rcases hf with hf | hf
  · obtain ⟨i,hi,hf⟩ := List.mem_flatMap.mp hf
    have hi' := List.mem_range.mp hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact downL_capped D i hi'
    · exact upL_capped D i hi'
    · exact downR_capped D i hi'
    · exact upR_capped D i hi'
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact leaf_capped D
    · exact entry_capped D
    · exact exit_capped D

end ResourceScanner
end TranscendentalSyntax
