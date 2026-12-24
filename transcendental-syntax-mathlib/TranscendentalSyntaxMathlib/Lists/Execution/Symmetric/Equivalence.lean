import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Groupoid
import TranscendentalSyntaxMathlib.Lists.Execution.Symmetric.Selection
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Weights

/-!
# The staging theorem as an equivalence of groupoids

Paper I (Structure) at main 0e8f3800, Theorem 4.24 (STR-066), the staging theorem, in its
programme form, for programmes whose clauses carry no groups: expansion is an equivalence of
groupoids from `Int_B(X_A + W)` to `Int_{A ∪ B}(X + W)`, for every `W` free of `A`, that keeps
weights and degrees, and its quasi-inverse is collapse.

As in `TranscendentalSyntaxMathlib.Lists.Execution.Symmetric.Adequacy`, `X_A` is read on its
skeletal presentation: the core's `X.hide A`, one labelled clause for each class `c` of `X` on `A`
(the residual of the representative `δ_c` that the execution fixes), with the automorphisms of
`δ_c` as its group. The paper's `X_A + W` is `W.union (X.hide A)`, and its `X + W` is
`W.union X`.

* **The two groupoids.** `AcceptedInteraction Y C`, for a programme `Y` whose clauses carry no
  groups, is `Int_C(Y)`: the interactions accepted over `Y` on `C`, with the isomorphisms of
  Definition 2.6 taken on the instances (`InstanceIso`). `StagedInteraction X A W B` is
  `Int_B(X_A + W)`: the interactions accepted over `W.union (X.hide A)` on `B`, with the symmetric
  isomorphisms (`SymmetricIso`), which carry an automorphism of `δ_c` at each instance of a class
  `c`: the isomorphisms of Definition 3.12 over the skeletal presentation.
* **Expansion** (`expansionFunctor`) is the functor `E` of
  `SymmetricIso.acceptedExpansion`, fully faithful (`expansionFullyFaithful`, from
  `SymmetricIso.acceptedExpansion_bijective_of_avoids`).
* **Collapse** (`collapse`): on objects, the core's contraction of an accepted interaction over
  `X + W` along its blocks (`blockContraction`, the core's `Staging.Contraction`), which cuts
  along the links on `A` and sends each block to the class of `X` on `A` that it represents,
  through an isomorphism onto the representative; on isomorphisms, the unique isomorphism whose
  expansion is the given one, read through these contractions.
* **The equivalence** (`stagingEquivalence`): expansion and collapse, with the composites
  isomorphic to the identities (`stagingEquivalence_unitIso`, `stagingEquivalence_counitIso`):
  `E ∘ Col` by the isomorphisms of the contractions (`collapseIso`), and `Col ∘ E` by their
  preimages.
* **Weights and degrees** (`interactionWeight_expansionFunctor`,
  `interactionDegree_expansionFunctor`, `interactionWeight_collapse`,
  `interactionDegree_collapse`). The weight of an interaction is the product of the weights of
  its instances, its degree their sum (`interactionDegree`); the class of `X` on `A` at a residual
  instance has the weight and the degree of its representative (`classWeight`, `classDegree`),
  those of the object `δ_c` of `X_A`. Expansion keeps both, as it replaces each residual instance
  by the instances of `δ_c` (`interactionWeight_expand`, `interactionDegree_expand`), and so does
  collapse. Expansion keeps residuals up to variants (`residual_expansionFunctor`).

**Deviations from the paper.** The paper's `X_A` is the whole groupoid `Int_A(X)`, and its
collapse needs no choice: a block is itself an object of `X_A`. On the skeletal presentation a
block must be carried onto the representative of its class, so collapse chooses an isomorphism
for each block, and the composites are isomorphic to the identities through these isomorphisms
rather than through renamings of instances alone. The paper's equivalence is over `Rc`; the
library has no groupoid `Rc` and no residual functor on isomorphisms, so the statement over `Rc`
is kept on objects: residuals up to variants. The paper's identification of `X_A` with its
skeletal presentation (Lemma A.2, execution respects equivalence) is not formalised.

Core declarations used: `Staging.Contraction`, `Staging.Contraction.nonempty`,
`Staging.Contraction.contracted`, `Staging.Contraction.iso`, `Staging.Contraction.admissible`,
`Staging.expand_instances`, `Staging.admissible_expand`, `Programme.accepted_blockOf`,
`Programme.accepted_of_iso`, `Programme.accepted_of_accepted_expand`,
`Programme.values_union_eq_direct`, `Programme.residual_expand_variant`,
`ProgrammeExecution.isomorphic_rep`. Package declarations used: `InstanceIso`,
`InstanceIso.ofIso`, `SymmetricIso`, `SymmetricIso.acceptedExpansion` and its laws,
`SymmetricIso.acceptedExpansion_bijective_of_avoids`, `accepted_union_hide_or_iff`,
`accepted_expand_or`, `linksAtInstances_rep`, `interactionWeight`, `interactionWeight_eq`.
-/

namespace Contraction

open CategoryTheory TranscendentalSyntax Staging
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

/-- **The degree of an interaction**: the sum of the degrees of the indices of its instances,
the degree `n(Γ) = Σ_v n(x_v)` of an object of an execution (Paper I, Definition 3.14). -/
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

/-! ## The two groupoids -/

section Groupoids

variable {Symbol : Type v} {ι : Type u}

variable (Y : Programme ι Symbol) (C : Symbol → Prop) in
/-- **The groupoid `Int_C(Y)`** of a programme whose clauses carry no groups (Paper I,
Definition 3.13): its interactions accepted on `C`. Its morphisms are the isomorphisms of
Definition 2.6, taken on the instances (`InstanceIso`). -/
structure AcceptedInteraction where
  /-- The interaction. -/
  interaction : TranscendentalSyntax.Interaction ι
  /-- It is accepted over `Y` on `C`. -/
  accepted : Y.Accepted C interaction

variable {Y : Programme ι Symbol} {C : Symbol → Prop}

instance : Groupoid (AcceptedInteraction Y C) where
  Hom δ δ' := InstanceIso δ.interaction δ'.interaction
  id δ := InstanceIso.refl δ.interaction
  comp f g := f.trans g
  id_comp _ := InstanceIso.ext (Equiv.refl_trans _)
  comp_id _ := InstanceIso.ext (Equiv.trans_refl _)
  assoc _ _ _ := InstanceIso.ext (Equiv.trans_assoc _ _ _)
  inv f := f.symm
  inv_comp _ := InstanceIso.ext (Equiv.symm_trans_self _)
  comp_inv _ := InstanceIso.ext (Equiv.self_trans_symm _)

theorem AcceptedInteraction.hom_def (δ δ' : AcceptedInteraction Y C) :
    (δ ⟶ δ') = InstanceIso δ.interaction δ'.interaction :=
  rfl

variable [DecidableEq Symbol] {κ : Type u}

variable (X : Programme ι Symbol) (A : Symbol → Prop) (W : Programme κ Symbol)
  (B : Symbol → Prop) in
/-- **The groupoid `Int_B(X_A + W)`**, with `X_A` read on its skeletal presentation (Paper I,
Definitions 3.13 and 3.14): the interactions accepted over `W.union (X.hide A)` on `B`. Its
morphisms are the symmetric isomorphisms (`SymmetricIso`), which carry an automorphism of the
representative of the class at each residual instance. -/
structure StagedInteraction where
  /-- The interaction. -/
  interaction : TranscendentalSyntax.Interaction (κ ⊕ ProgrammeExecution X A)
  /-- It is accepted over `W.union (X.hide A)` on `B`. -/
  accepted : (W.union (X.hide A)).Accepted B interaction

variable {X : Programme ι Symbol} {A : Symbol → Prop} {W : Programme κ Symbol}
  {B : Symbol → Prop}

noncomputable instance : Groupoid (StagedInteraction X A W B) where
  Hom δ δ' := SymmetricIso X.values (ProgrammeExecution.rep X A) δ.interaction δ'.interaction
  id δ := SymmetricIso.refl δ.interaction
  comp f g := f.trans linksAtInstances_rep g
  id_comp f := SymmetricIso.refl_trans linksAtInstances_rep f
  comp_id f := SymmetricIso.trans_refl linksAtInstances_rep f
  assoc f g h := SymmetricIso.trans_assoc linksAtInstances_rep f g h
  inv f := f.symm linksAtInstances_rep
  inv_comp f := SymmetricIso.symm_trans linksAtInstances_rep f
  comp_inv f := SymmetricIso.trans_symm linksAtInstances_rep f

theorem StagedInteraction.hom_def (δ δ' : StagedInteraction X A W B) :
    (δ ⟶ δ') =
      SymmetricIso X.values (ProgrammeExecution.rep X A) δ.interaction δ'.interaction :=
  rfl

end Groupoids

/-! ## Expansion and collapse -/

section Staging

variable {Symbol : Type v} [DecidableEq Symbol] {ι κ : Type u} {X : Programme ι Symbol}
  {A : Symbol → Prop} {W : Programme κ Symbol} {B : Symbol → Prop}

/-- **Expansion** (Paper I, Theorem 4.24): the functor `E` from `Int_B(X_A + W)` to
`Int_{A ∪ B}(X + W)`, for `W` free of `A`. It replaces each residual instance, which carries a
class `c` of `X` on `A`, by the instances of the representative `δ_c`, with its links; on a
symmetric isomorphism it is `E(π, g)` (`SymmetricIso.acceptedExpansion`). -/
noncomputable def expansionFunctor (hW : W.Avoids A) :
    StagedInteraction X A W B ⥤ AcceptedInteraction (W.union X) (fun s => A s ∨ B s) where
  obj δ := ⟨expand X.values (ProgrammeExecution.rep X A) δ.interaction,
    accepted_expand_or hW δ.accepted⟩
  map {δ δ'} f := SymmetricIso.acceptedExpansion δ.accepted δ'.accepted f
  map_id δ := SymmetricIso.acceptedExpansion_refl δ.accepted
  map_comp {δ δ' δ''} f g :=
    SymmetricIso.acceptedExpansion_trans δ.accepted δ'.accepted δ''.accepted f g

@[simp] theorem expansionFunctor_obj_interaction (hW : W.Avoids A)
    (δ : StagedInteraction X A W B) :
    ((expansionFunctor hW).obj δ).interaction =
      expand X.values (ProgrammeExecution.rep X A) δ.interaction :=
  rfl

/-- **Expansion is fully faithful**: a bijection on isomorphisms
(`SymmetricIso.acceptedExpansion_bijective_of_avoids`). -/
noncomputable def expansionFullyFaithful (hW : W.Avoids A) :
    (expansionFunctor (X := X) (B := B) hW).FullyFaithful where
  preimage {δ δ'} g := (Equiv.ofBijective _
    (SymmetricIso.acceptedExpansion_bijective_of_avoids hW δ.accepted δ'.accepted)).symm g
  map_preimage {δ δ'} g := (Equiv.ofBijective _
    (SymmetricIso.acceptedExpansion_bijective_of_avoids hW δ.accepted δ'.accepted)).apply_symm_apply g
  preimage_map {δ δ'} f := (Equiv.ofBijective _
    (SymmetricIso.acceptedExpansion_bijective_of_avoids hW δ.accepted δ'.accepted)).symm_apply_apply f

omit [DecidableEq Symbol] in
/-- The admissibility of an accepted interaction over `X + W`, read on the direct programme. -/
theorem AcceptedInteraction.admissible_direct
    (δ : AcceptedInteraction (W.union X) (fun s => A s ∨ B s)) :
    δ.interaction.Admissible (direct W.values X.values) (fun s => A s ∨ B s) := by
  rw [← Programme.values_union_eq_direct]
  exact δ.accepted.admissible

omit [DecidableEq Symbol] in
/-- The solvability of an accepted interaction over `X + W`, read on the direct programme. -/
theorem AcceptedInteraction.solvable_direct
    (δ : AcceptedInteraction (W.union X) (fun s => A s ∨ B s)) :
    δ.interaction.Solvable (direct W.values X.values) := by
  rw [← Programme.values_union_eq_direct]
  exact δ.accepted.solvable

/-- **The contraction of an accepted interaction along its blocks**: each block, the instances
of `X` joined by links on `A` to an instance that starts it, goes to one instance of the class of
`X` on `A` that it represents, through an isomorphism onto the representative (the core's
`Staging.Contraction`, which exists by `Staging.Contraction.nonempty`; the isomorphisms are
chosen). -/
noncomputable def blockContraction (hW : W.Avoids A)
    (δ : AcceptedInteraction (W.union X) (fun s => A s ∨ B s)) :
    Staging.Contraction W.values X.values A (ProgrammeExecution.rep X A) δ.interaction :=
  Classical.choice <| Staging.Contraction.nonempty δ.accepted.admissible.nonempty
    fun _ i hs _ => ⟨_, ProgrammeExecution.isomorphic_rep X A _
      (Programme.accepted_blockOf (fun _ => Or.inl) hW δ.accepted ⟨i, hs⟩)⟩

/-- The contraction of `δ` is accepted over `X_A + W` on `B`. -/
theorem accepted_blockContraction (hW : W.Avoids A)
    (δ : AcceptedInteraction (W.union X) (fun s => A s ∨ B s)) :
    (W.union (X.hide A)).Accepted B (blockContraction hW δ).contracted := by
  have hrepA := fun c => (ProgrammeExecution.rep_accepted X A c).admissible
  have hrepS := fun c => (ProgrammeExecution.rep_accepted X A c).solvable
  have hεa := (blockContraction hW δ).admissible δ.admissible_direct δ.solvable_direct hrepA hrepS
  have e := (blockContraction hW δ).iso δ.admissible_direct hrepA
  have hexp : (W.union X).Accepted (fun s => A s ∨ B s)
      (expand X.values (ProgrammeExecution.rep X A) (blockContraction hW δ).contracted) := by
    refine Programme.accepted_of_iso e δ.accepted ?_
    rw [Programme.values_union_eq_direct]
    exact admissible_expand (fun _ => Or.inl) hεa hrepA
  exact (accepted_union_hide_or_iff hW).1 (Programme.accepted_of_accepted_expand hεa hexp)

/-- **Collapse on objects**: the contraction of an accepted interaction over `X + W` on `A ∪ B`
along its blocks, an accepted interaction over `X_A + W` on `B`. -/
noncomputable def collapseObj (hW : W.Avoids A)
    (δ : AcceptedInteraction (W.union X) (fun s => A s ∨ B s)) : StagedInteraction X A W B :=
  ⟨(blockContraction hW δ).contracted, accepted_blockContraction hW δ⟩

/-- **The expansion of the collapse of `δ` is isomorphic to `δ`**, by the isomorphism of the
contraction. -/
noncomputable def collapseIso (hW : W.Avoids A)
    (δ : AcceptedInteraction (W.union X) (fun s => A s ∨ B s)) :
    (expansionFunctor hW).obj (collapseObj hW δ) ≅ δ :=
  (Groupoid.isoEquivHom _ _).symm
    (InstanceIso.ofIso ((blockContraction hW δ).iso δ.admissible_direct
      fun c => (ProgrammeExecution.rep_accepted X A c).admissible).symm)

/-- **Collapse** (Paper I, Theorem 4.24): the functor from `Int_{A ∪ B}(X + W)` to
`Int_B(X_A + W)` that contracts each accepted interaction along its blocks (`collapseObj`), and
sends an isomorphism to the unique isomorphism whose expansion it is, read through the
isomorphisms of the contractions (`collapseIso`). -/
noncomputable def collapse (hW : W.Avoids A) :
    AcceptedInteraction (W.union X) (fun s => A s ∨ B s) ⥤ StagedInteraction X A W B where
  obj := collapseObj hW
  map {δ δ'} f := (expansionFullyFaithful hW).preimage
    ((collapseIso hW δ).hom ≫ f ≫ (collapseIso hW δ').inv)
  map_id δ := (expansionFullyFaithful hW).map_injective (by simp)
  map_comp f g := (expansionFullyFaithful hW).map_injective (by simp)

@[simp] theorem collapse_obj (hW : W.Avoids A)
    (δ : AcceptedInteraction (W.union X) (fun s => A s ∨ B s)) :
    (collapse hW).obj δ = collapseObj hW δ :=
  rfl

/-- **The staging theorem, programme form** (Paper I, Theorem 4.24), for programmes whose clauses
carry no groups and `W` free of `A`: expansion is an equivalence from `Int_B(X_A + W)` to
`Int_{A ∪ B}(X + W)`, with collapse as its quasi-inverse; `Col ∘ E` and `E ∘ Col` are
isomorphic to the identities, by the preimages of the isomorphisms of the contractions and by
these isomorphisms. -/
noncomputable def stagingEquivalence (hW : W.Avoids A) :
    StagedInteraction X A W B ≌ AcceptedInteraction (W.union X) (fun s => A s ∨ B s) where
  functor := expansionFunctor hW
  inverse := collapse hW
  unitIso := NatIso.ofComponents
    (fun δ => ((expansionFullyFaithful hW).preimageIso
      (collapseIso hW ((expansionFunctor hW).obj δ))).symm)
    (fun f => (expansionFullyFaithful hW).map_injective (by simp [collapse]))
  counitIso := NatIso.ofComponents (collapseIso hW) (by simp [collapse])
  functor_unitIso_comp δ := by
    show (expansionFunctor hW).map ((expansionFullyFaithful hW).preimage
        (collapseIso hW ((expansionFunctor hW).obj δ)).inv) ≫
      (collapseIso hW ((expansionFunctor hW).obj δ)).hom = 𝟙 _
    rw [Functor.FullyFaithful.map_preimage, Iso.inv_hom_id]

@[simp] theorem stagingEquivalence_functor (hW : W.Avoids A) :
    (stagingEquivalence (X := X) (B := B) hW).functor = expansionFunctor hW :=
  rfl

@[simp] theorem stagingEquivalence_inverse (hW : W.Avoids A) :
    (stagingEquivalence (X := X) (B := B) hW).inverse = collapse hW :=
  rfl

/-- `E ∘ Col` is isomorphic to the identity by the isomorphisms of the contractions. -/
theorem stagingEquivalence_counitIso (hW : W.Avoids A)
    (δ : AcceptedInteraction (W.union X) (fun s => A s ∨ B s)) :
    (stagingEquivalence (X := X) (B := B) hW).counitIso.app δ = collapseIso hW δ :=
  rfl

/-- `Col ∘ E` is isomorphic to the identity by the preimages of the isomorphisms of the
contractions. -/
theorem stagingEquivalence_unitIso (hW : W.Avoids A) (δ : StagedInteraction X A W B) :
    (expansionFunctor hW).map ((stagingEquivalence (X := X) (B := B) hW).unitIso.hom.app δ) =
      (collapseIso hW ((expansionFunctor hW).obj δ)).inv :=
  (expansionFullyFaithful hW).map_preimage _

/-- Expansion is an equivalence. -/
instance (hW : W.Avoids A) : (expansionFunctor (X := X) (B := B) hW).IsEquivalence :=
  (stagingEquivalence hW).isEquivalence_functor

/-- Collapse is an equivalence. -/
instance (hW : W.Avoids A) : (collapse (X := X) (B := B) hW).IsEquivalence :=
  (stagingEquivalence hW).isEquivalence_inverse

/-- **Expansion keeps residuals** up to variants. -/
theorem residual_expansionFunctor (hW : W.Avoids A) (δ : StagedInteraction X A W B) :
    LabelledClause.Variant ((W.union X).residual ((expansionFunctor hW).obj δ).interaction)
      ((W.union (X.hide A)).residual δ.interaction) :=
  Programme.residual_expand_variant (fun _ => Or.inl) ((accepted_union_hide_or_iff hW).2 δ.accepted)

/-! ### Weights and degrees -/

variable (X A) in
/-- **The weight of a class** of `X` on `A`: the weight of its representative, the weight
`w(δ_c) = ∏_v w(x_v)` of the object `δ_c` of `X_A`. -/
noncomputable def classWeight (w : ι → ℝ≥0∞) (c : ProgrammeExecution X A) : ℝ≥0∞ :=
  interactionWeight w (ProgrammeExecution.rep X A c)

variable (X A) in
/-- **The degree of a class** of `X` on `A`: the degree of its representative, the degree
`n(δ_c) = Σ_v n(x_v)` of the object `δ_c` of `X_A`. -/
noncomputable def classDegree (n : ι → ℕ) (c : ProgrammeExecution X A) : ℕ :=
  interactionDegree n (ProgrammeExecution.rep X A c)

/-- **Expansion keeps weights** (Paper I, Theorem 4.24): with the weights of `W` and the weights
`w(δ_c)` of the classes of `X` on `A`, an accepted interaction over `X_A + W` has the weight of
its expansion. -/
theorem interactionWeight_expansionFunctor (hW : W.Avoids A) (wW : κ → ℝ≥0∞) (wX : ι → ℝ≥0∞)
    (δ : StagedInteraction X A W B) :
    interactionWeight (Sum.elim wW wX) ((expansionFunctor hW).obj δ).interaction =
      interactionWeight (Sum.elim wW (classWeight X A wX)) δ.interaction :=
  interactionWeight_expand _ wW wX δ.interaction

/-- **Expansion keeps degrees** (Paper I, Theorem 4.24). -/
theorem interactionDegree_expansionFunctor (hW : W.Avoids A) (nW : κ → ℕ) (nX : ι → ℕ)
    (δ : StagedInteraction X A W B) :
    interactionDegree (Sum.elim nW nX) ((expansionFunctor hW).obj δ).interaction =
      interactionDegree (Sum.elim nW (classDegree X A nX)) δ.interaction :=
  interactionDegree_expand _ nW nX δ.interaction

/-- **Collapse keeps weights.** -/
theorem interactionWeight_collapse (hW : W.Avoids A) (wW : κ → ℝ≥0∞) (wX : ι → ℝ≥0∞)
    (δ : AcceptedInteraction (W.union X) (fun s => A s ∨ B s)) :
    interactionWeight (Sum.elim wW (classWeight X A wX)) ((collapse hW).obj δ).interaction =
      interactionWeight (Sum.elim wW wX) δ.interaction := by
  rw [← interactionWeight_expansionFunctor hW]
  exact (interactionWeight_eq (collapseIso hW δ).hom).symm

/-- **Collapse keeps degrees.** -/
theorem interactionDegree_collapse (hW : W.Avoids A) (nW : κ → ℕ) (nX : ι → ℕ)
    (δ : AcceptedInteraction (W.union X) (fun s => A s ∨ B s)) :
    interactionDegree (Sum.elim nW (classDegree X A nX)) ((collapse hW).obj δ).interaction =
      interactionDegree (Sum.elim nW nX) δ.interaction := by
  rw [← interactionDegree_expansionFunctor hW]
  exact (interactionDegree_eq (collapseIso hW δ).hom).symm

end Staging

end Contraction
