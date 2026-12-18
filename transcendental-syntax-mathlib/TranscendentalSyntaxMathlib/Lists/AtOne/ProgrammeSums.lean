import TranscendentalSyntax.Execution.Reindexing
import TranscendentalSyntaxMathlib.Lists.AtOne.InstanceCounts
import TranscendentalSyntaxMathlib.Lists.AtOne.Presentation

/-! # Relabelling interactions and classes of programme sums -/

namespace Contraction.AtOne

open TranscendentalSyntax
open scoped ENNReal

universe u v
variable {Sym : Type u}

theorem countP_rep {ι : Type*} (p : ι → Bool) {P : ι → Clause Sym} {R : Set Sym}
    {δ : TranscendentalSyntax.Interaction ι} (h : δ.Accepted P (· ∈ R) .closed) :
    (Execution.rep P (· ∈ R) .closed (Execution.mk P (· ∈ R) .closed δ h)).instances.countP p =
      δ.instances.countP p := by
  obtain ⟨f⟩ := (isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_of_admissible h.admissible)
    (linksAtInstances_of_admissible (Execution.rep_accepted _ _ _ _).admissible)).1
    (Execution.isomorphic_rep _ _ _ δ h)
  exact countP_instances_eq p f

/-! ## Relabelling the instances -/

section Relabelling

variable {ι ι' : Type*}

theorem length_instances_reindex (e : ι → ι') (δ : TranscendentalSyntax.Interaction ι) :
    (δ.reindex e).instances.length = δ.instances.length :=
  List.length_map e

/-- A bijection of the instance numbers of two relabelled interactions, read on the
interactions. -/
def finReindexEquiv (e : ι → ι') {δ δ' : TranscendentalSyntax.Interaction ι}
    (f : Fin δ.instances.length ≃ Fin δ'.instances.length) :
    Fin (δ.reindex e).instances.length ≃ Fin (δ'.reindex e).instances.length where
  toFun n := ⟨f ⟨n, (length_instances_reindex e δ) ▸ n.2⟩,
    (length_instances_reindex e δ').symm ▸ (f _).2⟩
  invFun n := ⟨f.symm ⟨n, (length_instances_reindex e δ') ▸ n.2⟩,
    (length_instances_reindex e δ).symm ▸ (f.symm _).2⟩
  left_inv n := Fin.ext (by simp)
  right_inv n := Fin.ext (by simp)

/-- An isomorphism on the instances carries over to the relabellings along any map. -/
def _root_.Contraction.InstanceIso.reindex (e : ι → ι') {δ δ' : TranscendentalSyntax.Interaction ι}
    (f : InstanceIso δ δ') : InstanceIso (δ.reindex e) (δ'.reindex e) where
  toEquiv := finReindexEquiv e f.toEquiv
  index_eq n := by
    have h := f.index_eq ⟨n, (length_instances_reindex e δ) ▸ n.2⟩
    simp only [Fin.getElem_fin] at h ⊢
    exact (List.getElem_map e).trans ((congrArg e h).trans (List.getElem_map e).symm)
  linked_iff n m p q := f.linked_iff ⟨n, (length_instances_reindex e δ) ▸ n.2⟩
    ⟨m, (length_instances_reindex e δ) ▸ m.2⟩ p q

/-- An isomorphism on the instances of relabellings along an injective map comes from one of the
interactions. -/
def _root_.Contraction.InstanceIso.unreindex {e : ι → ι'} (he : Function.Injective e)
    {δ δ' : TranscendentalSyntax.Interaction ι}
    (g : InstanceIso (δ.reindex e) (δ'.reindex e)) : InstanceIso δ δ' where
  toEquiv :=
    { toFun := fun n => ⟨g.toEquiv ⟨n, (length_instances_reindex e δ).symm ▸ n.2⟩,
        (length_instances_reindex e δ') ▸ (g.toEquiv _).2⟩
      invFun := fun n => ⟨g.toEquiv.symm ⟨n, (length_instances_reindex e δ').symm ▸ n.2⟩,
        (length_instances_reindex e δ) ▸ (g.toEquiv.symm _).2⟩
      left_inv := fun n => Fin.ext (by simp only [Fin.eta, Equiv.symm_apply_apply])
      right_inv := fun n => Fin.ext (by simp only [Fin.eta, Equiv.apply_symm_apply]) }
  index_eq n := by
    have h := g.index_eq ⟨n, (length_instances_reindex e δ).symm ▸ n.2⟩
    simp only [Fin.getElem_fin] at h ⊢
    exact he ((List.getElem_map e).symm.trans (h.trans (List.getElem_map e)))
  linked_iff n m p q := g.linked_iff ⟨n, (length_instances_reindex e δ).symm ▸ n.2⟩
    ⟨m, (length_instances_reindex e δ).symm ▸ m.2⟩ p q

/-- Relabelling along an injective map carries the isomorphisms on the instances of two
interactions to those of their relabellings, and back. -/
def _root_.Contraction.InstanceIso.reindexEquiv {e : ι → ι'} (he : Function.Injective e)
    (δ δ' : TranscendentalSyntax.Interaction ι) :
    InstanceIso δ δ' ≃ InstanceIso (δ.reindex e) (δ'.reindex e) where
  toFun := InstanceIso.reindex e
  invFun := InstanceIso.unreindex he
  left_inv _ := InstanceIso.ext (Equiv.ext fun _ => Fin.ext rfl)
  right_inv _ := InstanceIso.ext (Equiv.ext fun _ => Fin.ext rfl)

/-- Relabelling along an injective map keeps the number of automorphisms. -/
theorem _root_.Contraction.InstanceIso.autCard_reindex {e : ι → ι'} (he : Function.Injective e)
    (δ : TranscendentalSyntax.Interaction ι) :
    InstanceIso.autCard (δ.reindex e) = InstanceIso.autCard δ :=
  (Nat.card_congr (InstanceIso.reindexEquiv he δ δ)).symm

/-- A class is the class of its representative. -/
theorem execution_mk_rep {Sym : Type*} {P : ι → Clause Sym} {A : Sym → Prop} {c : Completion}
    (κ : Execution P A c) : Execution.mk P A c (Execution.rep P A c κ)
      (Execution.rep_accepted P A c κ) = κ :=
  Execution.mk_out P A c κ

end Relabelling

/-! ## The classes of the left part of a sum of programmes -/

section SumProgramme

variable [DecidableEq Sym] {I K : Type v} (P : Programme Sym I) (Q : Programme Sym K)
  (R : Set Sym)

/-- The class of `P.sum Q` of a class of `P`: its instances read as instances of the left
part. -/
noncomputable def leftClass :
    Execution P.clause (· ∈ R) .closed → Execution (P.sum Q).clause (· ∈ R) .closed :=
  coarseClass (Q := P.sum Q) (e := Sum.inl) (fun _ => rfl) R

omit [DecidableEq Sym] in
theorem leftClass_mk {δ : TranscendentalSyntax.Interaction I}
    (h : δ.Accepted P.clause (· ∈ R) .closed) :
    leftClass P Q R (Execution.mk P.clause (· ∈ R) .closed δ h) =
      Execution.mk (P.sum Q).clause (· ∈ R) .closed (δ.reindex Sum.inl)
        ((accepted_reindex_closed_iff (Q := P.sum Q) (e := Sum.inl) (fun _ => rfl) _ δ).2 h) :=
  rfl

theorem residual_leftClass (κ : Execution P.clause (· ∈ R) .closed) :
    (P.sum Q).residual R (leftClass P Q R κ) = P.residual R κ :=
  residual_coarseClass (Q := P.sum Q) (e := Sum.inl) (fun _ => rfl) R κ

omit [DecidableEq Sym] in
theorem classWeight_leftClass (κ : Execution P.clause (· ∈ R) .closed) :
    (P.sum Q).classWeight R (leftClass P Q R κ) = P.classWeight R κ := by
  induction κ using Quotient.inductionOn with
  | h δ =>
    change (P.sum Q).classWeight R (leftClass P Q R (Execution.mk P.clause (· ∈ R) .closed δ.1 δ.2))
      = P.classWeight R (Execution.mk P.clause (· ∈ R) .closed δ.1 δ.2)
    rw [leftClass_mk, Programme.classWeight_mk, Programme.classWeight_mk, groupoidWeight,
      groupoidWeight, InstanceIso.autCard_reindex Sum.inl_injective, interactionWeight,
      interactionWeight, TranscendentalSyntax.Interaction.reindex_instances, List.map_map]
    rfl

omit [DecidableEq Sym] in
theorem countP_isRight_leftClass (κ : Execution P.clause (· ∈ R) .closed) :
    (Execution.rep (P.sum Q).clause (· ∈ R) .closed (leftClass P Q R κ)).instances.countP
      Sum.isRight = 0 := by
  induction κ using Quotient.inductionOn with
  | h δ =>
    change (Execution.rep (P.sum Q).clause (· ∈ R) .closed
      (leftClass P Q R (Execution.mk P.clause (· ∈ R) .closed δ.1 δ.2))).instances.countP
        Sum.isRight = 0
    rw [leftClass_mk, countP_rep, TranscendentalSyntax.Interaction.reindex_instances,
      List.countP_eq_zero]
    intro i hi
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hi
    simp

omit [DecidableEq Sym] in
theorem leftClass_injective : Function.Injective (leftClass P Q R) := by
  intro κ₁ κ₂ h
  induction κ₁ using Quotient.inductionOn with
  | h δ₁ =>
  induction κ₂ using Quotient.inductionOn with
  | h δ₂ =>
  change leftClass P Q R (Execution.mk P.clause (· ∈ R) .closed δ₁.1 δ₁.2) =
    leftClass P Q R (Execution.mk P.clause (· ∈ R) .closed δ₂.1 δ₂.2) at h
  rw [leftClass_mk, leftClass_mk, Execution.mk_eq_mk_iff] at h
  apply Quotient.sound
  have h₁ := (accepted_reindex_closed_iff (Q := P.sum Q) (e := Sum.inl) (fun _ => rfl) _ δ₁.1).2
    δ₁.2
  have h₂ := (accepted_reindex_closed_iff (Q := P.sum Q) (e := Sum.inl) (fun _ => rfl) _ δ₂.1).2
    δ₂.2
  obtain ⟨f⟩ := (isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_of_admissible h₁.admissible)
    (linksAtInstances_of_admissible h₂.admissible)).1 h
  exact (isomorphic_iff_nonempty_instanceIso (linksAtInstances_of_admissible δ₁.2.admissible)
    (linksAtInstances_of_admissible δ₂.2.admissible)).2
      ⟨InstanceIso.unreindex Sum.inl_injective f⟩

omit [DecidableEq Sym] in
theorem map_inl_filterMap_getLeft? :
    ∀ {l : List (I ⊕ K)}, l.countP Sum.isRight = 0 → (l.filterMap Sum.getLeft?).map Sum.inl = l
  | [], _ => rfl
  | .inl a :: l, h => by
    rw [List.countP_cons] at h
    simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false, add_zero] at h
    simp [map_inl_filterMap_getLeft? h]
  | .inr b :: l, h => by
    rw [List.countP_cons] at h
    simp at h

omit [DecidableEq Sym] in
theorem exists_leftClass_eq {κ : Execution (P.sum Q).clause (· ∈ R) .closed}
    (h : (Execution.rep (P.sum Q).clause (· ∈ R) .closed κ).instances.countP Sum.isRight = 0) :
    ∃ κ₀, leftClass P Q R κ₀ = κ := by
  set δ' := Execution.rep (P.sum Q).clause (· ∈ R) .closed κ with hδ'
  let δ : TranscendentalSyntax.Interaction I := ⟨δ'.instances.filterMap Sum.getLeft?, δ'.links⟩
  have hre : δ.reindex Sum.inl = δ' := by
    change (⟨(δ'.instances.filterMap Sum.getLeft?).map Sum.inl, δ'.links⟩ :
      TranscendentalSyntax.Interaction (I ⊕ K)) = δ'
    rw [map_inl_filterMap_getLeft? h]
  have hacc : δ.Accepted P.clause (· ∈ R) .closed :=
    (accepted_reindex_closed_iff (Q := P.sum Q) (e := Sum.inl) (fun _ => rfl) _ δ).1
      (hre ▸ Execution.rep_accepted _ _ _ κ)
  refine ⟨Execution.mk P.clause (· ∈ R) .closed δ hacc, ?_⟩
  rw [leftClass_mk]
  conv_rhs => rw [← execution_mk_rep κ]
  exact (Execution.mk_eq_mk_iff _ _).2 (by rw [hre]; exact Interaction.Isomorphic.refl _)

/-- **The classes of the left part.** The classes of `P.sum Q` whose instances all come from `P`
are the classes of `P`, with the same residuals and weights. -/
noncomputable def leftClassEquiv :
    Execution P.clause (· ∈ R) .closed ≃
      {κ : Execution (P.sum Q).clause (· ∈ R) .closed //
        (Execution.rep (P.sum Q).clause (· ∈ R) .closed κ).instances.countP Sum.isRight = 0} :=
  Equiv.ofBijective (fun κ => ⟨leftClass P Q R κ, countP_isRight_leftClass P Q R κ⟩)
    ⟨fun _ _ h => leftClass_injective P Q R (congrArg Subtype.val h),
      fun κ => (exists_leftClass_eq P Q R κ.2).elim fun κ₀ h => ⟨κ₀, Subtype.ext h⟩⟩

/-- The classes of `P.sum Q` without an instance from `Q` give `P`'s execution: in the lemma
"Records count instances" (LOG-152, being placed in Paper III (Logic) Section 5.6), part (2),
the interactions made of clauses of `ρ` alone give `ρ_R`. -/
theorem tsum_left_eq_execution (D : Configuration Sym) :
    ∑' κ : {κ : Execution (P.sum Q).clause (· ∈ R) .closed //
      (Execution.rep (P.sum Q).clause (· ∈ R) .closed κ).instances.countP Sum.isRight = 0 ∧
        (P.sum Q).residual R κ = D}, (P.sum Q).classWeight R κ = P.execution R D := by
  rw [Programme.execution_apply]
  let f : {κ : Execution P.clause (· ∈ R) .closed // P.residual R κ = D} ≃
      {κ : Execution (P.sum Q).clause (· ∈ R) .closed //
        (Execution.rep (P.sum Q).clause (· ∈ R) .closed κ).instances.countP Sum.isRight = 0 ∧
          (P.sum Q).residual R κ = D} :=
    ((leftClassEquiv P Q R).subtypeEquiv (p := fun κ => P.residual R κ = D)
      (q := fun κ => (P.sum Q).residual R κ.1 = D)
      fun κ => by
        change P.residual R κ = D ↔ (P.sum Q).residual R (leftClass P Q R κ) = D
        rw [residual_leftClass]).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun κ => (Execution.rep (P.sum Q).clause (· ∈ R) .closed κ).instances.countP
          Sum.isRight = 0)
        (fun κ => (P.sum Q).residual R κ = D))
  rw [← f.tsum_eq]
  exact tsum_congr fun κ => classWeight_leftClass P Q R κ.1

end SumProgramme

end Contraction.AtOne
