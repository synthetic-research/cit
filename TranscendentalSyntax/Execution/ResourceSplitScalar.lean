import TranscendentalSyntax.Execution.ResourceSplitPotential
import TranscendentalSyntax.Execution.ResourceSplitComposition

/-!
# No hidden scalar cycle in the split scanner

A directed cycle would give a strict cyclic descent of the potential
on its realized terms and port labels. The joint solution is arbitrary:
no assumption of groundness, good initial state or canonical word.
-/
namespace TranscendentalSyntax
namespace ResourceScanner
namespace Split

open ResourceInteraction FiniteUnification

theorem edge_values {D : Nat} {δ : Interaction (SplitSource D)} {i j : Nat}
    (ha : δ.Admissible (programme Subtype.val) selected)
    (he : Edge δ i j) (ρ : Nat → T) (hs : Solves (δ.equations (programme Subtype.val)) ρ) :
    let hb := edge_bound ha he
    let f := (δ.instances[i]'hb.1).val
    let g := (δ.instances[j]'hb.2).val
    f.output = g.input ∧ selected f.output ∧
      (rightArg Subtype.val δ i).subst ρ = (leftArg Subtype.val δ j).subst ρ := by
  dsimp
  have hb := edge_bound ha he
  have hpos := Interaction.literal_eq_some.mpr (pos_item (F := Subtype.val) (List.getElem?_eq_getElem hb.1))
  have hneg := Interaction.literal_eq_some.mpr (neg_item (F := Subtype.val) (List.getElem?_eq_getElem hb.2))
  have h₁ := argument_rightArg (F := Subtype.val) hb.1
  have h₂ := argument_leftArg (F := Subtype.val) hb.2
  rcases he with he | he
  · obtain ⟨a₀,b₀,ha',hb',hsel,hc⟩ := ha.complementary _ he
    have he₁ := Option.some.inj (ha'.symm.trans hpos)
    have he₂ := Option.some.inj (hb'.symm.trans hneg)
    subst a₀
    subst b₀
    exact ⟨hc.2.1,hsel,hs _ (Interaction.mem_equations_of_mem_links he h₁ h₂)⟩
  · obtain ⟨a₀,b₀,ha',hb',hsel,hc⟩ := ha.complementary _ he
    have he₁ := Option.some.inj (ha'.symm.trans hneg)
    have he₂ := Option.some.inj (hb'.symm.trans hpos)
    subst a₀
    subst b₀
    exact ⟨hc.2.1.symm,(congrArg selected hc.2.1).mp hsel,
      (hs _ (Interaction.mem_equations_of_mem_links he h₂ h₁)).symm⟩

theorem no_closed_cycle {D d : Nat} {δ : Interaction (SplitSource D)} {x : Nat → Nat}
    (ho : Order δ d x) (ha : δ.Accepted (programme Subtype.val) selected .closed) :
    ¬ Edge δ (x d) (x 0) := by
  intro hc
  obtain ⟨ρ,hρ⟩ := ha.solvable
  let f := fun j => flowAt Subtype.val δ (entry D) (x j)
  let l := fun j => (leftArg Subtype.val δ (x j)).subst ρ
  let r := fun j => (rightArg Subtype.val δ (x j)).subst ρ
  have hb : ∀ j ≤ d, x j < δ.instances.length := ho.1.1
  have hstep : ∀ j ≤ d, Step (f j) (l j) (r j) := by
    intro j hj
    refine ⟨fun z => ρ (slot (x j) z),?_,?_⟩
    · change (flowAt Subtype.val δ (entry D) (x j)).left.subst _ = _
      rw [flowAt_eq (entry D) (hb j hj)]
      change _ = (leftArg Subtype.val δ (x j)).subst ρ
      rw [leftArg_eq (List.getElem?_eq_getElem (hb j hj)),Term.subst_rename]
    · change (flowAt Subtype.val δ (entry D) (x j)).right.subst _ = _
      rw [flowAt_eq (entry D) (hb j hj)]
      change _ = (rightArg Subtype.val δ (x j)).subst ρ
      rw [rightArg_eq (List.getElem?_eq_getElem (hb j hj)),Term.subst_rename]
  have hlink : ∀ i j, i ≤ d → j ≤ d → Edge δ (x i) (x j) →
      (f i).output = (f j).input ∧ selected (f i).output ∧ r i = l j := by
    intro i j hi hj he
    have h := edge_values ha.admissible he ρ hρ
    change (flowAt Subtype.val δ (entry D) (x i)).output =
      (flowAt Subtype.val δ (entry D) (x j)).input ∧
      selected (flowAt Subtype.val δ (entry D) (x i)).output ∧ _ 
    rw [flowAt_eq (entry D) (hb i hi),flowAt_eq (entry D) (hb j hj)]
    exact h
  have hclose := hlink d 0 (by omega) (by omega) hc
  have hnext : ∀ j < d, (f j).output = (f (j+1)).input ∧ selected (f j).output ∧ r j = l (j+1) :=
    fun j hj => hlink j (j+1) (by omega) (by omega) (ho.1.2.2 j hj)
  have hout : ∀ j ≤ d, selected (f j).output := by
    intro j hj
    by_cases he : j = d
    · subst j
      exact hclose.2.1
    · exact (hnext j (by omega)).2.1
  have hin : ∀ j ≤ d, selected (f j).input := by
    intro j hj
    cases j with
    | zero => rw [← hclose.1]; exact hclose.2.1
    | succ j =>
      have he := hnext j (by omega)
      rw [← he.1]
      exact he.2.1
  have hdesc : ∀ j ≤ d, splitPotential D (f j).output (r j) <
      splitPotential D (f j).input (l j) := by
    intro j hj
    have hf : f j ∈ combined D := by
      change flowAt Subtype.val δ (entry D) (x j) ∈ combined D
      rw [flowAt_eq (entry D) (hb j hj)]
      exact (δ.instances[x j]'(hb j hj)).property
    exact hidden_descent D _ hf (hin j hj) (hout j hj) _ _ (hstep j hj)
  have hle : ∀ j ≤ d, splitPotential D (f j).input (l j) ≤
      splitPotential D (f 0).input (l 0) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.le_refl _
    | succ j ih =>
      intro hj
      have h := hdesc j (by omega)
      have he := hnext j (by omega)
      rw [he.1,he.2.2] at h
      exact Nat.le_trans (Nat.le_of_lt h) (ih (by omega))
  have h := hdesc d (by omega)
  rw [hclose.1,hclose.2.2] at h
  exact (Nat.not_lt_of_ge (hle d (by omega))) h

theorem combined_scalar_absent (D : Nat) :
    ¬ GroundSemantics.ClassGroundSupport (operand (combined D)) selected [] := by
  rw [← GroundSemantics.symbolic_class_iff]
  rintro ⟨δ,ha,_,ρ,hρ⟩
  obtain ⟨d,x,ho⟩ := order_exists ha.admissible
  have hc := no_closed_cycle ho ha
  obtain ⟨μ,hμ⟩ := Interaction.solvable_iff_unifier.mp ha.solvable
  have hp := split_resolventWith_pair ho ha hc μ
  rw [Interaction.resolvent,hμ,Option.getD_some] at hρ
  have h := (hp.map (Item.subst ρ)).symm.trans hρ
  have hlen := h.length_eq
  cases hlen

theorem composition_scalar_absent (D : Nat) :
    ¬ GroundSemantics.ClassGroundSupport
      (GroundSemantics.add (operand (F D)) (operand (G D))) selected [] := by
  have he := GroundSemantics.execution_ground_congruence _ _ .stop
    (combined_add_equivalent D) selected
  exact fun h => combined_scalar_absent D ((he []).mpr h)

end Split
end ResourceScanner
end TranscendentalSyntax
