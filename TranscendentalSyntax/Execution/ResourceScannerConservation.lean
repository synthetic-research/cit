import TranscendentalSyntax.Execution.ResourceScannerSize

/-!
# Exact node conservation in the compensated scanner

The ballast drops by 6i+2 nodes on descent; the remaining record
and frame grow by exactly the same amount. This holds for arbitrary
symbolic substitution images, not only ground terms.
-/
namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceOverlay ResourceInteraction

private theorem square_step (i : Nat) :
    3*(i+1)*(i+1) = 3*i*i+6*i+3 := by
  simp only [Nat.mul_add,Nat.add_mul]
  omega

private theorem ballast_nonnegative (D i k : Nat) (h : i+k=D) :
    D+3*i*i ≤ 3*D*D+i := by
  induction k generalizing i with
  | zero =>
    have he : i = D := by omega
    subst i
    omega
  | succ k ih =>
    have hn := ih (i+1) (by omega)
    rw [square_step] at hn
    omega

theorem ballast_drop (D i : Nat) (hi : i < D) :
    nodes (ballast D i) = nodes (ballast D (i+1)) + 6*i+2 := by
  have h := ballast_nonnegative D (i+1) (D-(i+1)) (by omega)
  rw [square_step] at h
  unfold ballast
  rw [nodes_pad,nodes_pad]
  simp only [nodes,square_step]
  omega

theorem left_nodes (D i : Nat) (hi : i < D) (q q' : Phase) (X Y Z : T) :
    nodes (record D i q (.pair X Y) Z) =
      nodes (record D (i+1) q' X (frameL i Y Z)) := by
  rw [nodes_record,nodes_record,ballast_drop D i hi]
  simp only [frameL,nodes,nodes_pad]
  omega

theorem right_nodes (D i : Nat) (hi : i < D) (q q' : Phase) (X Y Z : T) :
    nodes (record D i q (.pair X Y) Z) =
      nodes (record D (i+1) q' Y (frameR i X Z)) := by
  rw [nodes_record,nodes_record,ballast_drop D i hi]
  simp only [frameR,nodes,nodes_pad]
  omega

theorem scanner_step_nodes (D : Nat) (f : Flow Sym) (hf : f ∈ source D)
    (x y : T) (h : Step f x y) : nodes x = nodes y := by
  rw [source,List.mem_append] at hf
  rcases hf with hf | hf
  · obtain ⟨i,hi,hf⟩ := List.mem_flatMap.mp hf
    have hi' := List.mem_range.mp hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · obtain ⟨X,Y,Z,rfl,rfl⟩ := (downL_step D i x y).mp h
      exact left_nodes D i hi' _ _ X Y Z
    · obtain ⟨X,Y,Z,rfl,rfl⟩ := (upL_step D i x y).mp h
      exact (left_nodes D i hi' _ _ X Y Z).symm
    · obtain ⟨X,Y,Z,rfl,rfl⟩ := (downR_step D i x y).mp h
      exact right_nodes D i hi' _ _ X Y Z
    · obtain ⟨X,Y,Z,rfl,rfl⟩ := (upR_step D i x y).mp h
      exact (right_nodes D i hi' _ _ X Y Z).symm
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · obtain ⟨F,C,rfl,rfl⟩ := (leaf_step D x y).mp h
      rw [nodes_record,nodes_record]
    · obtain ⟨_,_,he⟩ := (entry_step D x y).mp h
      rw [he]
    · obtain ⟨_,_,he⟩ := (exit_step D x y).mp h
      rw [he]

theorem source_conserves_nodes (D : Nat) (f : Flow Sym) (hf : f ∈ source D)
    (ρ : Nat → T) : nodes (f.left.subst ρ) = nodes (f.right.subst ρ) :=
  scanner_step_nodes D f hf _ _ ⟨ρ,rfl,rfl⟩

theorem scanner_run_nodes (D : Nat) (w : List (Flow Sym))
    (hw : ∀ f ∈ w, f ∈ source D) (x y : T) (h : Run w x y) : nodes x = nodes y := by
  induction w generalizing x with
  | nil =>
    change x = y at h
    rw [h]
  | cons f fs ih =>
    obtain ⟨z,hstep,hrun⟩ := h
    exact (scanner_step_nodes D f (hw f (by simp)) x z hstep).trans
      (ih (fun g hg => hw g (List.mem_cons.mpr (Or.inr hg))) z hrun)

end ResourceScanner
end TranscendentalSyntax
