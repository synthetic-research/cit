import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Weights
import TranscendentalSyntax.Staging.Staging

/-!
# Degrees, and expansion keeps weights and degrees

Paper I (Structure) at main 0e8f3800, Proposition 3.14(3) (STR-031): an interaction over a
programme has the weight `w(Γ) = ∏_v w(x_v)` and the degree `n(Γ) = Σ_v n(x_v)`, both constant
on classes; and the part of Theorem 4.24 (STR-066) that says that expansion keeps weights and
degrees, for programmes whose clauses carry no groups.

* **Degrees** (`interactionDegree`): the degree of an interaction is the sum of the degrees of
  the indices of its instances, with the degrees `n : ι → ℕ` kept beside the programme, as the
  weights are (`interactionWeight`). Isomorphic interactions have the same degree
  (`interactionDegree_eq`), as isomorphisms permute the instances and keep their indices
  (`InstanceIso.sum_map_instances`).
* **Expansion keeps weights and degrees** (`interactionWeight_expand`,
  `interactionDegree_expand`): when each instance of a piece `k` is given the weight (degree) of
  the interaction `rep k`, an interaction has the weight (degree) of its expansion, which
  replaces that instance by the instances of `rep k`.
* **The weights and degrees of `X_A`** (`classWeight`, `classDegree`): on the skeletal
  presentation of `X_A` (the core's `X.hide A`), the class `c` has the weight and the degree of
  its representative `δ_c`, those of an object of `X_A` (Paper I, Definition 3.15). They differ
  from the weights `w(δ_c) / |Aut(δ_c)|` of the residual programme with the groups forgotten
  (`hiddenWeight`), which Theorem 6.9 uses. The class of an accepted interaction has its degree
  (`classDegree_mk_of_accepted`), as its representative is isomorphic to it.

Core declarations used: `Staging.expand`, `Staging.expand_instances`, `Staging.block`,
`ProgrammeExecution.rep`, `ProgrammeExecution.mk`, `ProgrammeExecution.rep_accepted`,
`ProgrammeExecution.isomorphic_rep`, `Programme.Accepted`, `Programme.Accepted.admissible`.
Package declarations used: `InstanceIso`, `interactionWeight`, `linksAtInstances_of_admissible`,
`isomorphic_iff_nonempty_instanceIso`.
-/

namespace Contraction

open TranscendentalSyntax Staging
open scoped ENNReal

universe u v

/-! ## Degrees -/

namespace InstanceIso

variable {ι : Type u} {δ δ' : TranscendentalSyntax.Interaction ι}

/-- An isomorphism on the instances keeps the sum of any function of the indices of the
instances. -/
theorem sum_map_instances {M : Type*} [AddCommMonoid M] (f : InstanceIso δ δ') (g : ι → M) :
    (δ'.instances.map g).sum = (δ.instances.map g).sum := by
  rw [← Fin.sum_univ_fun_getElem, ← Fin.sum_univ_fun_getElem]
  refine (Fintype.sum_equiv f.toEquiv _ _ fun n => ?_).symm
  have := f.index_eq n
  simp only [Fin.getElem_fin] at this
  rw [this]

end InstanceIso

section Degrees

variable {ι : Type u}

/-- **The degree of an interaction** (Paper I, Proposition 3.14(3)): the sum
`n(Γ) = Σ_v n(x_v)` of the degrees of the indices of its instances. -/
def interactionDegree (n : ι → ℕ) (δ : TranscendentalSyntax.Interaction ι) : ℕ :=
  (δ.instances.map n).sum

/-- Isomorphic interactions have the same degree. -/
theorem interactionDegree_eq {n : ι → ℕ} {δ δ' : TranscendentalSyntax.Interaction ι}
    (f : InstanceIso δ δ') : interactionDegree n δ' = interactionDegree n δ :=
  f.sum_map_instances n

end Degrees

/-! ## Expansion keeps weights and degrees -/

section Expansion

variable {ι : Type u} {ι' : Type u} {K : Type u} {Symbol : Type v} {Ψ : ι → Clause Symbol}

/-- **Expansion keeps weights**: with the weight of its piece at each instance of a piece, an
interaction has the weight of its expansion. -/
theorem interactionWeight_expand (rep : K → TranscendentalSyntax.Interaction ι)
    (wW : ι' → ℝ≥0∞) (wX : ι → ℝ≥0∞) (ε : TranscendentalSyntax.Interaction (ι' ⊕ K)) :
    interactionWeight (Sum.elim wW wX) (expand Ψ rep ε) =
      interactionWeight (Sum.elim wW fun k => interactionWeight wX (rep k)) ε := by
  unfold interactionWeight
  rw [expand_instances]
  generalize ε.instances = L
  induction L with
  | nil => simp
  | cons s L ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons,
        List.prod_cons]
      cases s with
      | inl j => simp [block]
      | inr k => simp [block, List.map_map, Function.comp_def]

/-- **Expansion keeps degrees**: with the degree of its piece at each instance of a piece, an
interaction has the degree of its expansion. -/
theorem interactionDegree_expand (rep : K → TranscendentalSyntax.Interaction ι)
    (nW : ι' → ℕ) (nX : ι → ℕ) (ε : TranscendentalSyntax.Interaction (ι' ⊕ K)) :
    interactionDegree (Sum.elim nW nX) (expand Ψ rep ε) =
      interactionDegree (Sum.elim nW fun k => interactionDegree nX (rep k)) ε := by
  unfold interactionDegree
  rw [expand_instances]
  generalize ε.instances = L
  induction L with
  | nil => simp
  | cons s L ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
        List.sum_cons]
      cases s with
      | inl j => simp [block]
      | inr k => simp [block, List.map_map, Function.comp_def]

end Expansion

/-! ## The weights and degrees of an execution -/

section Classes

variable {Symbol : Type v} [DecidableEq Symbol] {ι : Type u}

variable (X : Programme ι Symbol) (A : Symbol → Prop)

/-- **The weight of a class** of `X` on `A` (Paper I, Definition 3.15): the weight of its
representative, `w(δ_c) = ∏_v w(x_v)`, the weight of the object `δ_c` of `X_A`. -/
noncomputable def classWeight (w : ι → ℝ≥0∞) (c : ProgrammeExecution X A) : ℝ≥0∞ :=
  interactionWeight w (ProgrammeExecution.rep X A c)

/-- **The degree of a class** of `X` on `A` (Paper I, Definition 3.15): the degree of its
representative, `n(δ_c) = Σ_v n(x_v)`, the degree of the object `δ_c` of `X_A`. -/
noncomputable def classDegree (n : ι → ℕ) (c : ProgrammeExecution X A) : ℕ :=
  interactionDegree n (ProgrammeExecution.rep X A c)

omit [DecidableEq Symbol] in
/-- **The degree of the class of an accepted interaction** is its degree: the representative of
the class is isomorphic to the interaction, and isomorphic interactions have the same degree. For
weights, the counterpart is `groupoidWeight_rep_mk`. -/
theorem classDegree_mk_of_accepted (n : ι → ℕ) {δ : TranscendentalSyntax.Interaction ι}
    (h : X.Accepted A δ) :
    classDegree X A n (ProgrammeExecution.mk X A δ h) = interactionDegree n δ := by
  obtain ⟨f⟩ := (isomorphic_iff_nonempty_instanceIso (linksAtInstances_of_admissible h.admissible)
    (linksAtInstances_of_admissible (ProgrammeExecution.rep_accepted X A _).admissible)).1
    (ProgrammeExecution.isomorphic_rep X A δ h)
  exact interactionDegree_eq f

end Classes

end Contraction
