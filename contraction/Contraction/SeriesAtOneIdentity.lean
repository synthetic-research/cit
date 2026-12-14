import Contraction.SeriesAtOne
import TranscendentalSyntax.Examples.Classes

/-!
# Identity of execution at one

Direct empty-selection identity on arbitrary extended nonnegative
configuration series. The proof uses native closed singleton classes,
not evaluation of a graded identity.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- With nothing selected, every single instance is accepted. -/
theorem single_empty_accepted (P : ι → Clause Symbol) (i : ι) :
    (Interaction.single i).Accepted P (fun _ => False) .closed :=
  Interaction.single_accepted (fun _ _ _ h => h)

/-- With nothing selected, no link is admissible, and connectedness
forces the interaction to consist of a single instance. -/
theorem empty_accepted_eq_single (P : ι → Clause Symbol)
    {δ : TranscendentalSyntax.Interaction ι}
    (h : δ.Accepted P (fun _ => False) .closed) :
    ∃ i, δ = Interaction.single i :=
  h.admissible.eq_single (h.admissible.links_eq_nil fun _ _ _ _ _ _ _ _ ha => ha.elim)

/-- Every finite instance permutation of a singleton is trivial. -/
theorem single_autCard (i : ι) : InstanceIso.autCard (Interaction.single i) = 1 := by
  apply InstanceIso.autCard_eq_one_iff.2
  intro e n
  apply Fin.ext
  have h₁ := (e.toEquiv n).isLt
  have h₂ := n.isLt
  simp only [Interaction.single, List.length_singleton] at h₁ h₂
  omega

theorem single_groupoidWeight (w : ι → ℝ≥0∞) (i : ι) :
    groupoidWeight w (Interaction.single i) = w i := by
  unfold groupoidWeight interactionWeight
  rw [single_autCard]
  simp [Interaction.single]

/-- The slot renaming of a singleton extends to a permutation on the
finite set of variables occurring in the source clause. -/
theorem single_slot_configuration (L : Clause Symbol) :
    Configuration.mk (L.map (Item.rename (slot 0))) = Configuration.mk L := by
  classical
  let S := varSet L
  let V := S ∪ S.image (slot 0)
  obtain ⟨p, hp, _⟩ := exists_perm_extend
    (S := S) (V := V) (f := slot 0) Finset.subset_union_left
    (fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    (fun _ _ _ _ h => (slot_injective h).2)
  have he : L.map (Item.rename (slot 0)) = L.map (Item.rename p) := by
    apply List.map_congr_left
    intro e he
    exact Item.subst_congr fun x hx => by rw [hp x (mem_varSet.2 ⟨e, he, hx⟩)]
  rw [he, Configuration.mk_map_rename]

/-- A singleton's identity substitution is principal because there
are no equations. Compare it to the computed principal unifier. -/
theorem single_residual_configuration [DecidableEq Symbol]
    (P : ι → Clause Symbol) (i : ι) :
    Configuration.mk ((Interaction.single i).resolvent P) = Configuration.mk (P i) := by
  have hprincipal : FiniteUnification.Principal
      ((Interaction.single i).equations P) Term.var := by
    refine ⟨?_, fun ρ _ => ⟨ρ, fun _ => rfl⟩⟩
    simp [Interaction.single, Interaction.equations, FiniteUnification.Solves]
  obtain ⟨μ, hμ⟩ := Interaction.solvable_iff_unifier.1 (Interaction.single_solvable P i)
  have hres : (Interaction.single i).resolvent P =
      (Interaction.single i).resolventWith P μ := by
    simp [Interaction.resolvent, hμ]
  rw [hres]
  calc
    _ = Configuration.mk ((Interaction.single i).resolventWith P Term.var) :=
      configuration_eq_of_clauseVariant
        (Interaction.resolventWith_variant (Interaction.unifier_principal hμ) hprincipal)
    _ = Configuration.mk ((P i).map (Item.rename (slot 0))) := by
      rw [Interaction.resolventWith_single]
      simp only [Item.subst_var]
    _ = _ := single_slot_configuration (P i)

/-- Every source index gives its own singleton execution class. -/
def emptyClass (P : ι → Clause Symbol) (i : ι) :
    Execution P (fun _ => False) .closed :=
  Execution.mk P (fun _ => False) .closed (Interaction.single i) (single_empty_accepted P i)

theorem emptyClass_bijective (P : ι → Clause Symbol) :
    Function.Bijective (emptyClass P) := by
  constructor
  · intro i j h
    exact Interaction.isomorphic_single_iff.1 (Quotient.exact h)
  · intro c
    obtain ⟨i, hi⟩ := empty_accepted_eq_single P
      (Execution.rep_accepted P (fun _ => False) .closed c)
    have hIso : TranscendentalSyntax.Interaction.Isomorphic
        (Execution.rep P (fun _ => False) .closed c) (Interaction.single i) := by
      rw [hi]
      exact TranscendentalSyntax.Interaction.Isomorphic.refl _
    exact ⟨i, (Execution.eq_mk_of_isomorphic (single_empty_accepted P i) hIso).symm⟩

theorem emptyClass_residual [DecidableEq Symbol] (P : ι → Clause Symbol) (i : ι) :
    Configuration.mk (Execution.resolvent P (fun _ => False) .closed (emptyClass P i)) =
      Configuration.mk (P i) :=
  (residualConfiguration_mk P _ _ (single_empty_accepted P i)).trans
    (single_residual_configuration P i)

theorem emptyClass_weight (P : ι → Clause Symbol) (w : ι → ℝ≥0∞) (i : ι) :
    groupoidWeight w (Execution.rep P (fun _ => False) .closed (emptyClass P i)) = w i :=
  (native_groupoidWeight_rep_mk P _ w _ (single_empty_accepted P i)).trans
    (single_groupoidWeight w i)

/-- The source-to-execution bijection restricts to each coefficient. -/
noncomputable def emptyResidualEquiv [DecidableEq Symbol]
    (P : ι → Clause Symbol) (C : Configuration Symbol) :
    {i : ι // Configuration.mk (P i) = C} ≃
    {c : Execution P (fun _ => False) .closed //
      Configuration.mk (Execution.resolvent P (fun _ => False) .closed c) = C} :=
  Equiv.ofBijective (fun i => ⟨emptyClass P i.1, (emptyClass_residual P i.1).trans i.2⟩) (by
    constructor
    · intro i j h
      exact Subtype.ext ((emptyClass_bijective P).1 (congrArg Subtype.val h))
    · intro c
      obtain ⟨i, hi⟩ := (emptyClass_bijective P).2 c.1
      refine ⟨⟨i, ?_⟩, Subtype.ext hi⟩
      exact (emptyClass_residual P i).symm.trans
        ((congrArg (fun d => Configuration.mk
          (Execution.resolvent P (fun _ => False) .closed d)) hi).trans c.2))

/-- **Empty-selection identity on arbitrary indexed presentations.** -/
theorem executeIndexed_empty [DecidableEq Symbol]
    (P : ι → Clause Symbol) (w : ι → ℝ≥0∞) :
    executeIndexed P w (fun _ => False) = present P w := by
  funext C
  unfold executeIndexed present
  let e := emptyResidualEquiv P C
  calc
    _ = ∑' i : {i : ι // Configuration.mk (P i) = C},
      groupoidWeight w (Execution.rep P (fun _ => False) .closed (e i).1) :=
      (e.tsum_eq (fun c : {c : Execution P (fun _ => False) .closed //
        Configuration.mk (Execution.resolvent P (fun _ => False) .closed c) = C} =>
        groupoidWeight w (Execution.rep P (fun _ => False) .closed c.1))).symm
    _ = _ := tsum_congr fun i => emptyClass_weight P w i.1

/-- Canonical representation presents exactly the input series. -/
theorem present_representative (S : SeriesAtOne Symbol) :
    present representative S = S := by
  classical
  funext C
  unfold present
  let e : {D : Configuration Symbol // Configuration.mk (representative D) = C} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨C, mk_representative C⟩
      left_inv := fun D => Subtype.ext ((mk_representative D.1).symm.trans D.2).symm
      right_inv := fun p => by cases p; rfl }
  calc
    _ = ∑' p : Unit, S (e.symm p).1 :=
      (e.symm.tsum_eq (fun D : {D : Configuration Symbol //
        Configuration.mk (representative D) = C} => S D.1)).symm
    _ = _ := by simp [e]

/-- **The identity law of canonical at-one execution.** -/
theorem execute_empty [DecidableEq Symbol] (S : SeriesAtOne Symbol) :
    execute S (fun _ => False) = S := by
  unfold execute
  rw [executeIndexed_empty, present_representative]

end SeriesAtOne
end Contraction
