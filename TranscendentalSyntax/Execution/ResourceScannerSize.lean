import TranscendentalSyntax.Execution.ResourceTraversal

/-!
# Size accounting and the public full-prefix relation

The public word includes both boundary flows. Its exact relation
is the common full binary focus with stop context. The finite source
has quadratic per-side size and linear rule count.
-/
namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceOverlay ResourceInteraction

theorem nodes_pad (n : Nat) (t : T) :
    nodes (padN n t) = 2*n + nodes t := by
  induction n with
  | zero => simp [padN]
  | succ n ih =>
    simp only [padN,nodes,ih]
    omega

theorem nodes_ballast (D i : Nat) : nodes (ballast D i) ≤ 3*D*D+i+1 := by
  unfold ballast
  rw [nodes_pad]
  simp only [nodes]
  have h := Nat.sub_le (3*D*D+i) (D+3*i*i)
  omega

theorem nodes_record (D i : Nat) (q : Phase) (F C : T) :
    nodes (record D i q F C) =
      4 + nodes (ballast D i) + 2*(2*D+i) + 2*(2*D-2*i) + nodes F + nodes C := by
  simp only [record,nodes,nodes_pad]
  omega

theorem record_size (D i : Nat) (hi : i ≤ D) (q : Phase) (F C : T) :
    nodes (record D i q F C) ≤ 3*D*D+11*D+5+nodes F+nodes C := by
  rw [nodes_record]
  have hb := nodes_ballast D i
  omega

def sourceBound (D : Nat) : Nat := 3*D*D+20*D+20

theorem split_size (D i : Nat) (hi : i ≤ D) (q : Phase) :
    nodes (splitSource D i q) ≤ sourceBound D := by
  have h := record_size D i hi q (.pair (.var 0) (.var 1)) (.var 2)
  simp only [nodes] at h
  unfold splitSource sourceBound
  omega

theorem leftTarget_size (D i : Nat) (hi : i < D) (q : Phase) :
    nodes (leftTarget D i q) ≤ sourceBound D := by
  have h := record_size D (i+1) (by omega) q (.var 0) (frameL i (.var 1) (.var 2))
  simp only [frameL,nodes,nodes_pad] at h
  unfold leftTarget sourceBound frameL
  omega

theorem rightTarget_size (D i : Nat) (hi : i < D) (q : Phase) :
    nodes (rightTarget D i q) ≤ sourceBound D := by
  have h := record_size D (i+1) (by omega) q (.var 1) (frameR i (.var 0) (.var 2))
  simp only [frameR,nodes,nodes_pad] at h
  unfold rightTarget sourceBound frameR
  omega

theorem leaf_record_size (D : Nat) (q : Phase) :
    nodes (record D D q (.var 0) (.var 1)) ≤ sourceBound D := by
  have h := record_size D D (Nat.le_refl _) q (.var 0) (.var 1)
  simp only [nodes] at h
  unfold sourceBound
  omega

theorem boundary_record_size (D : Nat) (q : Phase) :
    nodes (record D 0 q (.var 0) (.symbol .stop)) ≤ sourceBound D := by
  have h := record_size D 0 (Nat.zero_le _) q (.var 0) (.symbol .stop)
  simp only [nodes] at h
  unfold sourceBound
  omega

theorem source_size (D : Nat) (f : Flow Sym) (hf : f ∈ source D) :
    nodes f.left ≤ sourceBound D ∧ nodes f.right ≤ sourceBound D := by
  rw [source,List.mem_append] at hf
  rcases hf with hf | hf
  · obtain ⟨i,hi,hf⟩ := List.mem_flatMap.mp hf
    have hi' := List.mem_range.mp hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨split_size D i (by omega) _,leftTarget_size D i hi' _⟩
    · exact ⟨leftTarget_size D i hi' _,split_size D i (by omega) _⟩
    · exact ⟨split_size D i (by omega) _,rightTarget_size D i hi' _⟩
    · exact ⟨rightTarget_size D i hi' _,split_size D i (by omega) _⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨leaf_record_size D _,leaf_record_size D _⟩
    · exact ⟨boundary_record_size D _,boundary_record_size D _⟩
    · exact ⟨boundary_record_size D _,boundary_record_size D _⟩

/-- A full binary term whose leaves are distinct interval-labelled variables. -/
def fullTree : Nat → Nat → T
  | 0,s => .var s
  | h+1,s => .pair (fullTree h s) (fullTree h (s+2^h))

theorem full_fullTree (h s : Nat) : Full h (fullTree h s) := by
  induction h generalizing s with
  | zero => trivial
  | succ h ih => exact ⟨ih s,ih (s+2^h)⟩

theorem holes_fullTree (h s : Nat) : holes (fullTree h s) = 2^h := by
  induction h generalizing s with
  | zero => rfl
  | succ h ih => simp only [fullTree,holes,ih,Nat.pow_succ]; omega

theorem count_fullTree (h s x : Nat) :
    ResourceClosure.countVar x (fullTree h s) =
      if s ≤ x ∧ x < s+2^h then 1 else 0 := by
  induction h generalizing s with
  | zero =>
    by_cases he : x = s
    · subst x
      simp [fullTree,ResourceClosure.countVar]
    · have hn : ¬ (s ≤ x ∧ x < s+2^0) := by simp; omega
      simp [fullTree,ResourceClosure.countVar,he,hn]
  | succ h ih =>
    simp only [fullTree,ResourceClosure.countVar,ih,Nat.pow_succ]
    by_cases hL : s ≤ x ∧ x < s+2^h
    · have hR : ¬ (s+2^h ≤ x ∧ x < s+2^h+2^h) := by omega
      have hAll : s ≤ x ∧ x < s+2^h*2 := by omega
      simp [hL,hR,hAll]
    · by_cases hR : s+2^h ≤ x ∧ x < s+2^h+2^h
      · have hAll : s ≤ x ∧ x < s+2^h*2 := by omega
        simp [hR,hAll]
      · have hAll : ¬ (s ≤ x ∧ x < s+2^h*2) := by omega
        simp [hL,hR,hAll]

theorem linear_fullTree (h s : Nat) : Linear (fullTree h s) := by
  apply (ResourceClosure.linear_iff_count _).mpr
  intro x
  rw [count_fullTree]
  split <;> omega

theorem entry_step (D : Nat) (x y : T) :
    Step (entry D) x y ↔ ∃ F : T,
      x = record D 0 .enter F (.symbol .stop) ∧ y = x := by
  constructor
  · rintro ⟨ρ,hx,hy⟩
    refine ⟨ρ 0,by simpa [entry,subst_record] using hx.symm,?_⟩
    exact hy.symm.trans hx
  · rintro ⟨F,rfl,rfl⟩
    exact ⟨fun _ => F,by simp [entry,subst_record],by simp [entry,subst_record]⟩

theorem exit_step (D : Nat) (x y : T) :
    Step (exit D) x y ↔ ∃ F : T,
      x = record D 0 .done F (.symbol .stop) ∧ y = x := by
  constructor
  · rintro ⟨ρ,hx,hy⟩
    refine ⟨ρ 0,by simpa [exit,subst_record] using hx.symm,?_⟩
    exact hy.symm.trans hx
  · rintro ⟨F,rfl,rfl⟩
    exact ⟨fun _ => F,by simp [exit,subst_record],by simp [exit,subst_record]⟩

def publicWord (D : Nat) : List (Flow Sym) :=
  [entry D] ++ (scanWord D 0 D ++ [exit D])

theorem public_exact (D : Nat) (x y : T) :
    Run (publicWord D) x y ↔ ∃ F : T, Full D F ∧
      x = record D 0 .enter F (.symbol .stop) ∧ y = record D 0 .done F (.symbol .stop) := by
  simp only [publicWord,run_append,run_single]
  constructor
  · rintro ⟨a,he,b,hs,hx⟩
    obtain ⟨F,hF,ha⟩ := (entry_step D x a).mp he
    obtain ⟨G,C,hG,hx',hb⟩ := (scan_exact D 0 D (by omega) a b).mp hs
    obtain ⟨hFG,hC⟩ := record_inj ((ha.trans hF).symm.trans hx')
    subst G
    subst C
    obtain ⟨_,_,hy⟩ := (exit_step D b y).mp hx
    exact ⟨F,hG,hF,hy.trans hb⟩
  · rintro ⟨F,hF,rfl,rfl⟩
    refine ⟨_,(entry_step D _ _).mpr ⟨F,rfl,rfl⟩,_,?_,(exit_step D _ _).mpr ⟨F,rfl,rfl⟩⟩
    exact (scan_exact D 0 D (by omega) _ _).mpr ⟨F,.symbol .stop,hF,rfl,rfl⟩

theorem public_length (D : Nat) : (publicWord D).length + 2 = 5*2^D := by
  have h := scanWord_length D 0 D
  simp only [publicWord,List.length_append,List.length_cons,List.length_nil]
  omega

theorem public_mem (D : Nat) (f : Flow Sym) (hf : f ∈ publicWord D) : f ∈ source D := by
  simp only [publicWord,List.mem_append,List.mem_singleton] at hf
  rcases hf with rfl | hf | rfl
  · simp [source]
  · exact scanWord_mem D 0 D (by omega) f hf
  · simp [source]

/-- The prescribed public word admits a realization with all 2^D
independent variable payloads left symbolic. -/
theorem public_symbolic (D : Nat) :
    Run (publicWord D)
      (record D 0 .enter (fullTree D 0) (.symbol .stop))
      (record D 0 .done (fullTree D 0) (.symbol .stop)) :=
  (public_exact D _ _).mpr ⟨fullTree D 0,full_fullTree D 0,rfl,rfl⟩

end ResourceScanner
end TranscendentalSyntax
