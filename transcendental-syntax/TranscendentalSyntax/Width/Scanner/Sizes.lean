import TranscendentalSyntax.Width.Scanner.Conservation
import TranscendentalSyntax.Interactions.Renaming

/-!
# The flows of the scanner: balance, sizes and ranks

Paper IV, Theorem 3.3(1) (*The scanner*, RES-013): the `4D + 3` flows of the
scanner `σ_D` are balanced and size-preserving; the flows down and up have
rank `3`, the leaf rank `2`, and the entry and the exit rank `1`; and each
argument has at most `3D² + 7D + 9` nodes (`scanner_flows`).

The size of a term is its number of nodes, `nodes`. A record at level
`i ≤ D` has `ξ_i + |t| + |t'|` nodes, with `ξ_i = 3D² - 3i² + 7D - i + 5`
(`nodes_record_exact`), as the proof in Paper IV counts; so the arguments
of the flows down and up at level `i` have `3D² - 3i² + 7D - i + 9` nodes,
those of the leaf `6D + 7` and those of the entry and the exit
`3D² + 7D + 7`. The bound `3D² + 7D + 9` is reached at level `0` when
`D ≥ 1` (`argument_bound_attained`).

The rank of a flow is its number of distinct variables (Paper IV,
Definition 2.3), `flowRank`. A flow is balanced when its arguments are
linear and give each variable the same depth, `Linear` and `Profile`, as in
`source_capped`; on a balanced flow the rank is the number of occurrences of
variables in the left argument (`balanced_rank`), and on the flows of the
scanner also in the right argument (`source_ranks`).
-/
namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceOverlay ResourceClosure ResourceInteraction

theorem three_square_succ (i : Nat) : 3*(i+1)*(i+1) = 3*i*i+6*i+3 := by
  simp only [Nat.mul_add,Nat.add_mul]
  omega

private theorem ballast_count (D i k : Nat) (h : i+k = D) :
    nodes (ballast D i) + D + 3*i*i = 3*D*D + i + 1 := by
  induction k generalizing i with
  | zero =>
    have he : i = D := by omega
    subst i
    unfold ballast
    rw [nodes_pad]
    simp only [nodes]
    omega
  | succ k ih =>
    have h₁ := ih (i+1) (by omega)
    rw [three_square_succ] at h₁
    rw [ballast_drop D i (by omega)]
    omega

/-- The ballast `bl_i` at level `i ≤ D` has `(D - i)(3D + 3i - 1) + 1`
nodes. -/
theorem nodes_ballast_exact (D i : Nat) (hi : i ≤ D) :
    nodes (ballast D i) + D + 3*i*i = 3*D*D + i + 1 :=
  ballast_count D i (D-i) (by omega)

/-- A record at level `i ≤ D` has `ξ_i + |t| + |t'|` nodes, with
`ξ_i = 3D² - 3i² + 7D - i + 5`. -/
theorem nodes_record_exact (D i : Nat) (hi : i ≤ D) (q : Phase) (F C : T) :
    nodes (record D i q F C) + 3*i*i + i = 3*D*D + 7*D + 5 + nodes F + nodes C := by
  rw [nodes_record]
  have hb := nodes_ballast_exact D i hi
  omega

/-- The bound `3D² + 7D + 9` of Paper IV, Theorem 3.3(1), on the nodes of
each argument of the scanner. -/
def argumentBound (D : Nat) : Nat := 3*D*D+7*D+9

/-- The arguments `enter_i((y_0, y_1), y_2)`, `turn_i((y_0, y_1), y_2)` and
`done_i((y_0, y_1), y_2)` have `3D² - 3i² + 7D - i + 9` nodes. -/
theorem nodes_splitSource (D i : Nat) (hi : i ≤ D) (q : Phase) :
    nodes (splitSource D i q) + 3*i*i + i = argumentBound D := by
  have h := nodes_record_exact D i hi q (.pair (.var 0) (.var 1)) (.var 2)
  simp only [nodes] at h
  unfold splitSource argumentBound
  omega

theorem nodes_frameL (i : Nat) (Y Z : T) :
    nodes (frameL i Y Z) = 6*i+5 + nodes Y + nodes Z := by
  simp only [frameL,nodes,nodes_pad]
  omega

theorem nodes_frameR (i : Nat) (X Z : T) :
    nodes (frameR i X Z) = 6*i+5 + nodes X + nodes Z := by
  simp only [frameR,nodes,nodes_pad]
  omega

/-- The other arguments of the flows down and up at level `i < D` have as
many nodes. -/
theorem nodes_leftTarget (D i : Nat) (hi : i < D) (q : Phase) :
    nodes (leftTarget D i q) + 3*i*i + i = argumentBound D := by
  have h := nodes_record_exact D (i+1) hi q (.var 0) (frameL i (.var 1) (.var 2))
  rw [nodes_frameL,three_square_succ] at h
  simp only [nodes] at h
  unfold leftTarget argumentBound
  omega

theorem nodes_rightTarget (D i : Nat) (hi : i < D) (q : Phase) :
    nodes (rightTarget D i q) + 3*i*i + i = argumentBound D := by
  have h := nodes_record_exact D (i+1) hi q (.var 1) (frameR i (.var 0) (.var 2))
  rw [nodes_frameR,three_square_succ] at h
  simp only [nodes] at h
  unfold rightTarget argumentBound
  omega

/-- The arguments of the leaf have `6D + 7` nodes. -/
theorem nodes_leaf_record (D : Nat) (q : Phase) :
    nodes (record D D q (.var 0) (.var 1)) = 6*D+7 := by
  have h := nodes_record_exact D D (Nat.le_refl _) q (.var 0) (.var 1)
  simp only [nodes] at h
  omega

/-- The arguments of the entry and of the exit have `3D² + 7D + 7` nodes. -/
theorem nodes_boundary_record (D : Nat) (q : Phase) :
    nodes (record D 0 q (.var 0) (.symbol .stop)) = 3*D*D+7*D+7 := by
  have h := nodes_record_exact D 0 (Nat.zero_le _) q (.var 0) (.symbol .stop)
  simp only [nodes] at h
  omega

/-- **Each argument has at most `3D² + 7D + 9` nodes** (Paper IV,
Theorem 3.3(1)). -/
theorem source_nodes (D : Nat) (f : Flow Sym) (hf : f ∈ source D) :
    nodes f.left ≤ argumentBound D ∧ nodes f.right ≤ argumentBound D := by
  rw [source,List.mem_append] at hf
  rcases hf with hf | hf
  · obtain ⟨i,hi,hf⟩ := List.mem_flatMap.mp hf
    have hi' := List.mem_range.mp hi
    have hs := fun q => nodes_splitSource D i (Nat.le_of_lt hi') q
    have hl := fun q => nodes_leftTarget D i hi' q
    have hr := fun q => nodes_rightTarget D i hi' q
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · have h₁ := hs .enter
      have h₂ := hl .enter
      exact ⟨by change nodes (splitSource D i .enter) ≤ _; omega,
        by change nodes (leftTarget D i .enter) ≤ _; omega⟩
    · have h₁ := hl .done
      have h₂ := hs .turn
      exact ⟨by change nodes (leftTarget D i .done) ≤ _; omega,
        by change nodes (splitSource D i .turn) ≤ _; omega⟩
    · have h₁ := hs .turn
      have h₂ := hr .enter
      exact ⟨by change nodes (splitSource D i .turn) ≤ _; omega,
        by change nodes (rightTarget D i .enter) ≤ _; omega⟩
    · have h₁ := hr .done
      have h₂ := hs .done
      exact ⟨by change nodes (rightTarget D i .done) ≤ _; omega,
        by change nodes (splitSource D i .done) ≤ _; omega⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    unfold argumentBound
    rcases hf with rfl | rfl | rfl
    · have h₁ := nodes_leaf_record D .enter
      have h₂ := nodes_leaf_record D .done
      exact ⟨by change nodes (record D D .enter (.var 0) (.var 1)) ≤ _; omega,
        by change nodes (record D D .done (.var 0) (.var 1)) ≤ _; omega⟩
    · have h₁ := nodes_boundary_record D .enter
      exact ⟨by change nodes (record D 0 .enter (.var 0) (.symbol .stop)) ≤ _; omega,
        by change nodes (record D 0 .enter (.var 0) (.symbol .stop)) ≤ _; omega⟩
    · have h₁ := nodes_boundary_record D .done
      exact ⟨by change nodes (record D 0 .done (.var 0) (.symbol .stop)) ≤ _; omega,
        by change nodes (record D 0 .done (.var 0) (.symbol .stop)) ≤ _; omega⟩

/-- The bound is reached: when `D ≥ 1`, the left argument of the flow down
left at level `0` has `3D² + 7D + 9` nodes. -/
theorem argument_bound_attained (D : Nat) (hD : 0 < D) :
    nodes (downL D 0).left = argumentBound D ∧ 0 ∈ List.range D := by
  have h := nodes_splitSource D 0 (Nat.zero_le _) .enter
  exact ⟨by change nodes (splitSource D 0 .enter) = _; omega,List.mem_range.mpr hD⟩

/-- **The flows are size-preserving** (Paper IV, Theorem 3.3(1)): the two
arguments of each flow of the scanner have the same number of nodes. -/
theorem source_size_preserving (D : Nat) (f : Flow Sym) (hf : f ∈ source D) :
    nodes f.left = nodes f.right := by
  have h := source_conserves_nodes D f hf Term.var
  simpa only [Term.subst_id] using h

/-! ## Ranks -/

/-- The rank of a flow (Paper IV, Definition 2.3): its number of distinct
variables. -/
def flowRank (f : Flow Sym) : Nat := (f.left.vars ++ f.right.vars).eraseDups.length

theorem absent_iff (x : Nat) (t : T) : Term.Absent x t ↔ x ∉ t.vars := by
  induction t with
  | var y =>
    simp only [Term.Absent,Term.vars,List.mem_singleton]
    exact ⟨fun h h' => h h'.symm,fun h h' => h h'.symm⟩
  | symbol => simp [Term.Absent,Term.vars]
  | pair a b iha ihb => simp only [Term.Absent,Term.vars,List.mem_append,iha,ihb,not_or]

/-- A linear term has distinct variables. -/
theorem linear_nodup {t : T} (h : Linear t) : t.vars.Nodup := by
  induction t with
  | var => simp [Term.vars]
  | symbol => simp [Term.vars]
  | pair a b iha ihb =>
    obtain ⟨ha,hb,hd⟩ := h
    simp only [Term.vars]
    refine List.nodup_append.mpr ⟨iha ha,ihb hb,?_⟩
    intro x hx y hy hxy
    subst hxy
    exact (absent_iff x b).mp (hd x (fun h => (absent_iff x a).mp h hx)) hy

theorem holes_vars (t : T) : holes t = t.vars.length := by
  induction t with
  | var => rfl
  | symbol => rfl
  | pair a b iha ihb => simp only [holes,Term.vars,List.length_append,iha,ihb]

theorem measure_indicator (x : Nat) (t : T) (d : Nat) :
    0 < ResourceClosure.measure (fun y _ => if y = x then 1 else 0) d t ↔ x ∈ t.vars := by
  induction t generalizing d with
  | var y =>
    by_cases h : y = x
    · subst h
      simp [ResourceClosure.measure,Term.vars]
    · simp only [ResourceClosure.measure,Term.vars,List.mem_singleton,h,ite_false,
        Nat.lt_irrefl,false_iff]
      exact fun h' => h h'.symm
  | symbol => simp [ResourceClosure.measure,Term.vars]
  | pair a b iha ihb =>
    simp only [ResourceClosure.measure,Term.vars,List.mem_append,← iha (d+1),← ihb (d+1)]
    omega

/-- The variables of the right argument of a balanced flow are variables of
its left argument. -/
theorem profile_subset {a b : T} (h : Profile a b) : b.vars ⊆ a.vars := by
  intro x hx
  have e := h (fun y _ => if y = x then 1 else 0)
  have hb := (measure_indicator x b 0).mpr hx
  rw [← e] at hb
  exact (measure_indicator x a 0).mp hb

theorem eraseDups_of_nodup {l : List Nat} (h : l.Nodup) : l.eraseDups = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.eraseDups_cons]
    have ha : a ∉ l := (List.nodup_cons.mp h).1
    have hf : l.filter (fun b => !b == a) = l := by
      apply List.filter_eq_self.mpr
      intro b hb
      have : b ≠ a := fun e => ha (e ▸ hb)
      simpa using this
    rw [hf,ih (List.nodup_cons.mp h).2]

theorem removeAll_of_subset {l l' : List Nat} (h : l' ⊆ l) : l'.removeAll l = [] := by
  unfold List.removeAll
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  simpa using h hx

/-- On a balanced flow the rank is the number of occurrences of variables in
the left argument (Paper IV, the remark after Definition 2.3). -/
theorem balanced_rank (f : Flow Sym) (hl : Linear f.left) (hp : Profile f.left f.right) :
    flowRank f = holes f.left := by
  unfold flowRank
  rw [List.eraseDups_append,eraseDups_of_nodup (linear_nodup hl),
    removeAll_of_subset (profile_subset hp),List.eraseDups_nil,List.append_nil,holes_vars]

theorem vars_pad (n : Nat) (t : T) : (padN n t).vars = t.vars := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [padN,Term.vars,ih,List.nil_append]

theorem vars_record (D i : Nat) (q : Phase) (F C : T) :
    (record D i q F C).vars = F.vars ++ C.vars := by
  simp only [record,ballast,Term.vars,vars_pad,List.nil_append]

theorem holes_pad (n : Nat) (t : T) : holes (padN n t) = holes t := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [padN,holes,ih,Nat.zero_add]

theorem holes_record (D i : Nat) (q : Phase) (F C : T) :
    holes (record D i q F C) = holes F + holes C := by
  simp only [record,ballast,holes,holes_pad,Nat.zero_add]

theorem rank_downL (D i : Nat) : flowRank (downL D i) = 3 := by
  simp only [flowRank,downL,splitSource,leftTarget,frameL,vars_record,vars_pad,Term.vars,
    List.nil_append]
  decide

theorem rank_upL (D i : Nat) : flowRank (upL D i) = 3 := by
  simp only [flowRank,upL,splitSource,leftTarget,frameL,vars_record,vars_pad,Term.vars,
    List.nil_append]
  decide

theorem rank_downR (D i : Nat) : flowRank (downR D i) = 3 := by
  simp only [flowRank,downR,splitSource,rightTarget,frameR,vars_record,vars_pad,Term.vars,
    List.nil_append]
  decide

theorem rank_upR (D i : Nat) : flowRank (upR D i) = 3 := by
  simp only [flowRank,upR,splitSource,rightTarget,frameR,vars_record,vars_pad,Term.vars,
    List.nil_append]
  decide

theorem rank_leaf (D : Nat) : flowRank (leaf D) = 2 := by
  simp only [flowRank,leaf,vars_record,Term.vars]
  decide

theorem rank_entry (D : Nat) : flowRank (entry D) = 1 := by
  simp only [flowRank,entry,vars_record,Term.vars,List.append_nil]
  decide

theorem rank_exit (D : Nat) : flowRank (exit D) = 1 := by
  simp only [flowRank,exit,vars_record,Term.vars,List.append_nil]
  decide

/-- On each flow of the scanner the rank is the number of occurrences of
variables in either argument, and at most `3`. -/
theorem source_ranks (D : Nat) (f : Flow Sym) (hf : f ∈ source D) :
    flowRank f = holes f.left ∧ flowRank f = holes f.right ∧ flowRank f ≤ 3 := by
  rw [source,List.mem_append] at hf
  rcases hf with hf | hf
  · obtain ⟨i,_,hf⟩ := List.mem_flatMap.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · rw [rank_downL]
      simp [downL,splitSource,leftTarget,frameL,holes_record,holes_pad,holes]
    · rw [rank_upL]
      simp [upL,splitSource,leftTarget,frameL,holes_record,holes_pad,holes]
    · rw [rank_downR]
      simp [downR,splitSource,rightTarget,frameR,holes_record,holes_pad,holes]
    · rw [rank_upR]
      simp [upR,splitSource,rightTarget,frameR,holes_record,holes_pad,holes]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rw [rank_leaf]
      simp [leaf,holes_record,holes]
    · rw [rank_entry]
      simp [entry,holes_record,holes]
    · rw [rank_exit]
      simp [exit,holes_record,holes]

/-- **Theorem 3.3(1) of Paper IV** (*The scanner*, RES-013). The scanner has
`4D + 3` flows. They are balanced (linear arguments, each variable at the
same depth in both) and size-preserving, of rank at most `3`, and each of
their arguments has at most `3D² + 7D + 9` nodes; the flows down and up have
rank `3`, the leaf rank `2`, and the entry and the exit rank `1`. -/
theorem scanner_flows (D : Nat) :
    (source D).length = 4*D+3 ∧
    (∀ f ∈ source D, Linear f.left ∧ Linear f.right ∧ Profile f.left f.right ∧
      nodes f.left = nodes f.right ∧ flowRank f ≤ 3 ∧
      nodes f.left ≤ argumentBound D ∧ nodes f.right ≤ argumentBound D) ∧
    (∀ i < D, flowRank (downL D i) = 3 ∧ flowRank (upL D i) = 3 ∧
      flowRank (downR D i) = 3 ∧ flowRank (upR D i) = 3) ∧
    flowRank (leaf D) = 2 ∧ flowRank (entry D) = 1 ∧ flowRank (exit D) = 1 := by
  refine ⟨source_length D,fun f hf => ?_,fun i _ => ⟨rank_downL D i,rank_upL D i,
    rank_downR D i,rank_upR D i⟩,rank_leaf D,rank_entry D,rank_exit D⟩
  obtain ⟨h₁,h₂,h₃,_,_⟩ := source_capped D f hf
  exact ⟨h₁,h₂,h₃,source_size_preserving D f hf,(source_ranks D f hf).2.2,
    (source_nodes D f hf).1,(source_nodes D f hf).2⟩

end ResourceScanner
end TranscendentalSyntax
