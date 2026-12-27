import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Graded
import TranscendentalSyntax.Staging.Labelled.Probe

/-!
# Forgetting the groups with no hypothesis on `A` and `B`

Paper I (Structure) at main 0e8f3800, Theorems 6.8 (STR-108) and 6.9(3) (STR-109), for programmes
whose clauses carry no groups and `W` free of `A`, with no hypothesis on `A` and `B`, as in the
setting of Section 6.1 of the paper. There the comparison is
`q : π₀ Int_B(Y♭ + W) → π₀ Int_{A ∪ B}(X + W)`; the core's `Programme.expansionClass` is `q` only
for `A ⊆ B`, when `A ∪ B = B`.

* **The classes on `B` are those on `A ∪ B`** (`classEquivOfAccepted`, `orClassEquiv`). Over a
  programme, two selections that accept the same interactions have the same classes, with
  isomorphic representatives, so with residuals that are variants, the same degrees and the same
  groupoid weights. When `W` is free of `A`, no label of `Y♭ + W` is required on `A`, so an
  interaction over `Y♭ + W` is accepted on `B` exactly when it is accepted on `A ∪ B` (the core's
  `Programme.accepted_or_iff`). The bijection is stated for two programmes on the same indices
  as well; their graded weighted executions agree when the two give each accepted interaction
  residuals that are variants (`gradedWeightedExecution_eq_of_accepted_of_variant`).
* **The comparison** (`comparison`) is `Programme.expansionClass` on `A ∪ B` after this
  bijection, so each statement for `A ⊆ B` gives its statement for all `A` and `B`.
  Theorem 6.8(1): `q` is onto and keeps residuals up to variants (`comparison_surjective`,
  `residual_comparison`). (2): its fibres are the classes of the reattachments
  (`comparison_eq_iff`), finitely many (`finite_fibre_comparison`); it is injective
  at a class exactly when `Rig_exact` holds there (`comparison_injectiveAt_iff`); and the counts,
  for every reading of residuals that does not separate variants, summed over the degrees and
  degree by degree (`counts_eq_iff_or`, `mk_direct_lt_staged_or`, `countsByDegree_eq_iff_or`,
  `mk_direct_lt_staged_degree_or`). (3): `Rig_pub(A, B)` holds exactly when `q` is injective for
  every `W` free of `A`, and plain programmes suffice (`rigidPub_iff_or`, `rigidPub_iff_embed_or`),
  since `Rig_pub(A, A ∪ B)` is `Rig_pub(A, B)` (`rigidPub_or_iff`).
* **Theorem 6.9(3)**, its second identity, `μ((Y' + W)_B) = μ((X + W)_{A ∪ B})`, at every degree
  (`gradedWeightedExecution_union_hide_or`) and summed over the degrees
  (`weightedExecution_union_hide_or`), as the weighted executions of a programme on two selections
  that accept the same interactions agree (`gradedWeightedExecution_eq_of_accepted`,
  `weightedExecution_eq_of_accepted`).

Core declarations used: `Programme.accepted_or_iff`, `Programme.labelsNotRequired_hide`,
`Programme.LabelsNotRequired.union`, `Programme.expansionClass`,
`Programme.expansionClass_surjective`, `Programme.residual_expansionClass`,
`Programme.expansionClass_eq_iff`, `Programme.accepted_reattach_hide`,
`Programme.expansionClass_injectiveAt_iff`, `Programme.RigidPub`, `Programme.rigidPub_iff`,
`Programme.rigidPub_iff_embed`, `ProgrammeExecution.isomorphic_rep`,
`ProgrammeExecution.residual_mk`. Package declarations used: `InstanceIso.ofIso`,
`interactionDegree_eq`, `groupoidWeight_eq`, `classDegree`, `finite_fibre_expansionClass`,
`counts_eq_iff`, `mk_direct_lt_staged`, `countsByDegree_eq_iff`, `mk_direct_lt_staged_degree`,
`gradedWeightedExecution`, `tsum_gradedWeightedExecution`, `gradedWeightedExecution_union_hide`.
-/

namespace Contraction

open TranscendentalSyntax Staging Cardinal
open scoped ENNReal

universe u v

section ChangeOfSelection

variable {Symbol : Type v} [DecidableEq Symbol] {ι : Type u} {Y Y' : Programme ι Symbol}
  {C C' : Symbol → Prop}

/-- **Two selections that accept the same interactions have the same classes**, over one
programme or over two programmes on the same indices. -/
def classEquivOfAccepted (h : ∀ δ, Y.Accepted C δ ↔ Y'.Accepted C' δ) :
    ProgrammeExecution Y C ≃ ProgrammeExecution Y' C' :=
  Quotient.congr (Equiv.subtypeEquivRight h) fun _ _ => Iff.rfl

omit [DecidableEq Symbol] in
/-- The class map sends the class of an interaction to its class over the other selection. -/
theorem classEquivOfAccepted_mk (h : ∀ δ, Y.Accepted C δ ↔ Y'.Accepted C' δ)
    {δ : TranscendentalSyntax.Interaction ι} (hδ : Y.Accepted C δ) :
    classEquivOfAccepted h (ProgrammeExecution.mk Y C δ hδ) =
      ProgrammeExecution.mk Y' C' δ ((h δ).1 hδ) :=
  rfl

omit [DecidableEq Symbol] in
/-- The representatives of a class and of its image are isomorphic. -/
theorem isomorphic_rep_classEquivOfAccepted (h : ∀ δ, Y.Accepted C δ ↔ Y'.Accepted C' δ)
    (c : ProgrammeExecution Y C) :
    TranscendentalSyntax.Interaction.Isomorphic (ProgrammeExecution.rep Y C c)
      (ProgrammeExecution.rep Y' C' (classEquivOfAccepted h c)) := by
  obtain ⟨δ, hδ, rfl⟩ := ProgrammeExecution.exists_mk Y C c
  exact (ProgrammeExecution.isomorphic_rep Y C δ hδ).symm.trans
    (ProgrammeExecution.isomorphic_rep Y' C' δ ((h δ).1 hδ))

/-- A class and its image have residuals that are variants, when the two programmes give each
accepted interaction residuals that are variants. -/
theorem residual_classEquivOfAccepted_of_variant (h : ∀ δ, Y.Accepted C δ ↔ Y'.Accepted C' δ)
    (hr : ∀ δ, Y.Accepted C δ → LabelledClause.Variant (Y'.residual δ) (Y.residual δ))
    (c : ProgrammeExecution Y C) :
    LabelledClause.Variant (ProgrammeExecution.residual Y' C' (classEquivOfAccepted h c))
      (ProgrammeExecution.residual Y C c) := by
  obtain ⟨δ, hδ, rfl⟩ := ProgrammeExecution.exists_mk Y C c
  exact (ProgrammeExecution.residual_mk Y' C' δ ((h δ).1 hδ)).symm.trans
    ((hr δ hδ).trans (ProgrammeExecution.residual_mk Y C δ hδ))

/-- A class and its image have residuals that are variants. -/
theorem residual_classEquivOfAccepted (h : ∀ δ, Y.Accepted C δ ↔ Y.Accepted C' δ)
    (c : ProgrammeExecution Y C) :
    LabelledClause.Variant (ProgrammeExecution.residual Y C' (classEquivOfAccepted h c))
      (ProgrammeExecution.residual Y C c) :=
  residual_classEquivOfAccepted_of_variant h (fun _ _ => LabelledClause.Variant.refl _) c

omit [DecidableEq Symbol] in
/-- A class and its image have the same degree. -/
theorem classDegree_classEquivOfAccepted (h : ∀ δ, Y.Accepted C δ ↔ Y'.Accepted C' δ)
    (n : ι → ℕ) (c : ProgrammeExecution Y C) :
    classDegree Y' C' n (classEquivOfAccepted h c) = classDegree Y C n c :=
  (isomorphic_rep_classEquivOfAccepted h c).elim fun e => interactionDegree_eq (InstanceIso.ofIso e)

omit [DecidableEq Symbol] in
/-- The representatives of a class and of its image have the same groupoid weight. -/
theorem groupoidWeight_rep_classEquivOfAccepted (h : ∀ δ, Y.Accepted C δ ↔ Y'.Accepted C' δ)
    (w : ι → ℝ≥0∞) (c : ProgrammeExecution Y C) :
    groupoidWeight w (ProgrammeExecution.rep Y' C' (classEquivOfAccepted h c)) =
      groupoidWeight w (ProgrammeExecution.rep Y C c) :=
  (isomorphic_rep_classEquivOfAccepted h c).elim fun e => groupoidWeight_eq (InstanceIso.ofIso e)

/-- **The graded weighted executions of two programmes that accept the same interactions agree**,
when the two programmes give each accepted interaction residuals that are variants. -/
theorem gradedWeightedExecution_eq_of_accepted_of_variant
    (h : ∀ δ, Y.Accepted C δ ↔ Y'.Accepted C' δ)
    (hr : ∀ δ, Y.Accepted C δ → LabelledClause.Variant (Y'.residual δ) (Y.residual δ))
    (w : ι → ℝ≥0∞) (deg : ι → ℕ) (n : ℕ) (R : LabelledClause Symbol) :
    gradedWeightedExecution Y w deg C n R = gradedWeightedExecution Y' w deg C' n R :=
  gradedWeightedExecution_eq_of_equiv (classEquivOfAccepted h)
    (residual_classEquivOfAccepted_of_variant h hr) (classDegree_classEquivOfAccepted h deg)
    (groupoidWeight_rep_classEquivOfAccepted h w) n R

/-- **The graded weighted executions on two selections that accept the same interactions agree.** -/
theorem gradedWeightedExecution_eq_of_accepted (h : ∀ δ, Y.Accepted C δ ↔ Y.Accepted C' δ)
    (w : ι → ℝ≥0∞) (deg : ι → ℕ) (n : ℕ) (R : LabelledClause Symbol) :
    gradedWeightedExecution Y w deg C n R = gradedWeightedExecution Y w deg C' n R :=
  gradedWeightedExecution_eq_of_accepted_of_variant h
    (fun _ _ => LabelledClause.Variant.refl _) w deg n R

/-- **The weighted executions on two selections that accept the same interactions agree.** -/
theorem weightedExecution_eq_of_accepted (h : ∀ δ, Y.Accepted C δ ↔ Y.Accepted C' δ)
    (w : ι → ℝ≥0∞) (R : LabelledClause Symbol) :
    weightedExecution Y w C R = weightedExecution Y w C' R := by
  rw [← tsum_gradedWeightedExecution Y w (fun _ => 0), ← tsum_gradedWeightedExecution Y w
    (fun _ => 0)]
  exact tsum_congr fun n => gradedWeightedExecution_eq_of_accepted h w _ n R

end ChangeOfSelection

section Comparison

variable {Symbol : Type v} [DecidableEq Symbol] {ι κ : Type u} {X : Programme ι Symbol}
  {A : Symbol → Prop} {W : Programme κ Symbol} {B : Symbol → Prop}

/-- When `W` is free of `A`, an interaction over `Y♭ + W` is accepted on `B` exactly when it is
accepted on `A ∪ B`. -/
theorem accepted_union_hide_iff_or (hW : W.Avoids A)
    (δ : TranscendentalSyntax.Interaction (κ ⊕ ProgrammeExecution X A)) :
    (W.union (X.hide A)).Accepted B δ ↔ (W.union (X.hide A)).Accepted (fun s => A s ∨ B s) δ :=
  (Programme.accepted_or_iff ((Programme.labelsNotRequired_hide X A).union hW)).symm

/-- **The classes of `Y♭ + W` on `B` are its classes on `A ∪ B`**, when `W` is free of `A`. -/
noncomputable def orClassEquiv (hW : W.Avoids A) :
    ProgrammeExecution (W.union (X.hide A)) B ≃
      ProgrammeExecution (W.union (X.hide A)) (fun s => A s ∨ B s) :=
  classEquivOfAccepted (accepted_union_hide_iff_or hW)

/-- **The comparison** `q : π₀ Int_B(Y♭ + W) → π₀ Int_{A ∪ B}(X + W)` of Paper I, Section 6.1,
with no hypothesis on `A` and `B`: the class of the expansion. For `A ⊆ B` it is the core's
`Programme.expansionClass` after the bijection of classes. -/
noncomputable def comparison (hW : W.Avoids A) :
    ProgrammeExecution (W.union (X.hide A)) B →
      ProgrammeExecution (W.union X) (fun s => A s ∨ B s) :=
  fun c => Programme.expansionClass X A W _ (fun _ => Or.inl) (orClassEquiv hW c)

theorem comparison_mk (hW : W.Avoids A)
    {ε : TranscendentalSyntax.Interaction (κ ⊕ ProgrammeExecution X A)}
    (hε : (W.union (X.hide A)).Accepted B ε) :
    comparison hW (ProgrammeExecution.mk _ B ε hε) =
      Programme.expansionClass X A W _ (fun _ => Or.inl)
        (ProgrammeExecution.mk _ _ ε ((accepted_union_hide_iff_or hW ε).1 hε)) :=
  rfl

/-- **Theorem 6.8(1): `q` is onto**, with no hypothesis on `A` and `B`. -/
theorem comparison_surjective (hW : W.Avoids A) :
    Function.Surjective (comparison (X := X) (B := B) hW) :=
  (Programme.expansionClass_surjective (fun _ => Or.inl) hW).comp (orClassEquiv hW).surjective

/-- **Theorem 6.8(1): `q` keeps residuals** up to variants, with no hypothesis on `A` and `B`. -/
theorem residual_comparison (hW : W.Avoids A) (c : ProgrammeExecution (W.union (X.hide A)) B) :
    LabelledClause.Variant
      (ProgrammeExecution.residual (W.union X) (fun s => A s ∨ B s) (comparison hW c))
      (ProgrammeExecution.residual (W.union (X.hide A)) B c) :=
  (Programme.residual_expansionClass _ _).trans (residual_classEquivOfAccepted _ c)

/-- `q` keeps degrees, with the degree `n(δ_κ)` at a residual instance of the class `κ`. -/
theorem classDegree_comparison (hW : W.Avoids A) (nW : κ → ℕ) (nX : ι → ℕ)
    (c : ProgrammeExecution (W.union (X.hide A)) B) :
    classDegree (W.union X) (fun s => A s ∨ B s) (Sum.elim nW nX) (comparison hW c) =
      classDegree (W.union (X.hide A)) B (Sum.elim nW (classDegree X A nX)) c := by
  rw [comparison, classDegree_expansionClass]
  exact classDegree_classEquivOfAccepted _ _ c

/-- **Theorem 6.8(2): the fibres of `q` are finite**, with no hypothesis on `A` and `B`. -/
theorem finite_fibre_comparison (hW : W.Avoids A)
    (d : ProgrammeExecution (W.union X) (fun s => A s ∨ B s)) :
    Finite {c : ProgrammeExecution (W.union (X.hide A)) B // comparison hW c = d} :=
  have := finite_fibre_expansionClass (X := X) (W := W) (fun _ => Or.inl) d
  Finite.of_equiv _ (Equiv.subtypeEquiv (p := fun c => comparison hW c = d)
    (q := fun c' => Programme.expansionClass X A W _ (fun _ => Or.inl) c' = d)
    (orClassEquiv hW) fun _ => Iff.rfl).symm

/-- **Theorem 6.8(2): the fibres of `q`**, with no hypothesis on `A` and `B`: the classes with the
same image under `q` as the class of `ε` are the classes of the reattachments of `ε`. -/
theorem comparison_eq_iff (hW : W.Avoids A)
    {ε : TranscendentalSyntax.Interaction (κ ⊕ ProgrammeExecution X A)}
    (hε : (W.union (X.hide A)).Accepted B ε) (c : ProgrammeExecution (W.union (X.hide A)) B) :
    comparison hW c = comparison hW (ProgrammeExecution.mk _ B ε hε) ↔
      ∃ α : Nat → ∀ k, TranscendentalSyntax.Interaction.Iso (ProgrammeExecution.rep X A k)
          (ProgrammeExecution.rep X A k),
        c = ProgrammeExecution.mk _ B (reattach X.values (ProgrammeExecution.rep X A) ε α)
          (Programme.accepted_reattach_hide hε α) :=
  (Programme.expansionClass_eq_iff (fun _ => Or.inl) ((accepted_union_hide_iff_or hW ε).1 hε)
    (orClassEquiv hW c)).trans (exists_congr fun α => (orClassEquiv hW).apply_eq_iff_eq (x := c)
      (y := ProgrammeExecution.mk _ B (reattach X.values (ProgrammeExecution.rep X A) ε α)
        (Programme.accepted_reattach_hide hε α)))

/-- **Theorem 6.8(2): `q` is injective at a class exactly when `Rig_exact` holds there**, with no
hypothesis on `A` and `B`. -/
theorem comparison_injectiveAt_iff (hW : W.Avoids A)
    {ε : TranscendentalSyntax.Interaction (κ ⊕ ProgrammeExecution X A)}
    (hε : (W.union (X.hide A)).Accepted B ε) :
    (∀ c, comparison hW c = comparison hW (ProgrammeExecution.mk _ B ε hε) →
        c = ProgrammeExecution.mk _ B ε hε) ↔
      RigidAt X.values (ProgrammeExecution.rep X A) ε := by
  rw [← Programme.expansionClass_injectiveAt_iff (fun _ => Or.inl)
    ((accepted_union_hide_iff_or hW ε).1 hε)]
  constructor
  · intro h c' hc'
    obtain ⟨c, rfl⟩ := (orClassEquiv hW).surjective c'
    rw [h c hc']
    rfl
  · intro h c hc
    exact (orClassEquiv hW).injective (h _ hc)

/-- The staged classes that read as `K` on `B` and on `A ∪ B` are as many, for every reading
that does not separate variants and every property of degrees. -/
theorem mk_staged_or (hW : W.Avoids A) (r : LabelledClause Symbol → Prop)
    (hr : ∀ R R', LabelledClause.Variant R R' → r R → r R') (deg : κ ⊕ ProgrammeExecution X A → ℕ)
    (p : ℕ → Prop) :
    #{c : ProgrammeExecution (W.union (X.hide A)) B //
        r (ProgrammeExecution.residual (W.union (X.hide A)) B c) ∧
          p (classDegree (W.union (X.hide A)) B deg c)} =
      #{c : ProgrammeExecution (W.union (X.hide A)) (fun s => A s ∨ B s) //
        r (ProgrammeExecution.residual (W.union (X.hide A)) (fun s => A s ∨ B s) c) ∧
          p (classDegree (W.union (X.hide A)) (fun s => A s ∨ B s) deg c)} := by
  refine mk_congr (Equiv.subtypeEquiv (orClassEquiv hW) fun c => ?_)
  rw [orClassEquiv, classDegree_classEquivOfAccepted]
  exact and_congr_left' ⟨hr _ _ (residual_classEquivOfAccepted _ c).symm,
    hr _ _ (residual_classEquivOfAccepted _ c)⟩

/-- `q` is injective over the staged classes that read as `K` on `B` exactly when the comparison
for `A ⊆ A ∪ B` is injective over those that read as `K` on `A ∪ B`. -/
theorem injOn_comparison_iff (hW : W.Avoids A) (r : LabelledClause Symbol → Prop)
    (hr : ∀ R R', LabelledClause.Variant R R' → r R → r R') (deg : κ ⊕ ProgrammeExecution X A → ℕ)
    (p : ℕ → Prop) :
    Set.InjOn (comparison hW)
        {c : ProgrammeExecution (W.union (X.hide A)) B |
          r (ProgrammeExecution.residual (W.union (X.hide A)) B c) ∧
            p (classDegree (W.union (X.hide A)) B deg c)} ↔
      Set.InjOn (Programme.expansionClass X A W _ (fun _ => Or.inl))
        {c : ProgrammeExecution (W.union (X.hide A)) (fun s => A s ∨ B s) |
          r (ProgrammeExecution.residual (W.union (X.hide A)) (fun s => A s ∨ B s) c) ∧
            p (classDegree (W.union (X.hide A)) (fun s => A s ∨ B s) deg c)} := by
  have hmem : ∀ c : ProgrammeExecution (W.union (X.hide A)) B,
      (r (ProgrammeExecution.residual (W.union (X.hide A)) B c) ∧
          p (classDegree (W.union (X.hide A)) B deg c)) ↔
        (r (ProgrammeExecution.residual (W.union (X.hide A)) (fun s => A s ∨ B s)
            (orClassEquiv hW c)) ∧
          p (classDegree (W.union (X.hide A)) (fun s => A s ∨ B s) deg (orClassEquiv hW c))) := by
    intro c
    rw [orClassEquiv, classDegree_classEquivOfAccepted]
    exact and_congr_left' ⟨hr _ _ (residual_classEquivOfAccepted _ c).symm,
      hr _ _ (residual_classEquivOfAccepted _ c)⟩
  constructor
  · intro h c₁ h₁ c₂ h₂ heq
    obtain ⟨b₁, rfl⟩ := (orClassEquiv hW).surjective c₁
    obtain ⟨b₂, rfl⟩ := (orClassEquiv hW).surjective c₂
    exact congrArg _ (h ((hmem b₁).2 h₁) ((hmem b₂).2 h₂) heq)
  · intro h b₁ h₁ b₂ h₂ heq
    exact (orClassEquiv hW).injective (h ((hmem b₁).1 h₁) ((hmem b₂).1 h₂) heq)

/-- **Theorem 6.8(2), counts**, with no hypothesis on `A` and `B`: for every reading `r` of
residuals that does not separate variants, the counts of `(Y♭ + W)_B` and `(X + W)_{A ∪ B}`
agree exactly when `q` is injective over every configuration `K` with finitely many direct
classes. -/
theorem counts_eq_iff_or (hW : W.Avoids A)
    (r : LabelledClause Symbol → LabelledClause Symbol → Prop)
    (hr : ∀ R R' K, LabelledClause.Variant R R' → r R K → r R' K) :
    (∀ K, #{c // r (ProgrammeExecution.residual (W.union (X.hide A)) B c) K} =
        #{d // r (ProgrammeExecution.residual (W.union X) (fun s => A s ∨ B s) d) K}) ↔
      ∀ K, Finite {d // r (ProgrammeExecution.residual (W.union X) (fun s => A s ∨ B s) d) K} →
        Set.InjOn (comparison hW)
          {c | r (ProgrammeExecution.residual (W.union (X.hide A)) B c) K} := by
  have hmk : ∀ K, #{c // r (ProgrammeExecution.residual (W.union (X.hide A)) B c) K} =
      #{c // r (ProgrammeExecution.residual (W.union (X.hide A)) (fun s => A s ∨ B s) c) K} :=
    fun K => by
      have := mk_staged_or (X := X) (B := B) hW (r · K) (fun R R' h => hr R R' K h)
        (fun _ => 0) fun _ => True
      simpa only [and_true] using this
  have hinj : ∀ K, Set.InjOn (comparison hW)
        {c | r (ProgrammeExecution.residual (W.union (X.hide A)) B c) K} ↔
      Set.InjOn (Programme.expansionClass X A W _ (fun _ => Or.inl))
        {c | r (ProgrammeExecution.residual (W.union (X.hide A)) (fun s => A s ∨ B s) c) K} :=
    fun K => by
      have := injOn_comparison_iff (X := X) (B := B) hW (r · K) (fun R R' h => hr R R' K h)
        (fun _ => 0) fun _ => True
      simpa only [and_true] using this
  simp only [hmk, hinj]
  exact counts_eq_iff (fun _ => Or.inl) hW r hr

/-- **Theorem 6.8(2): more staged classes than direct ones where `q` is not injective**, with no
hypothesis on `A` and `B`. -/
theorem mk_direct_lt_staged_or (hW : W.Avoids A) (r : LabelledClause Symbol → Prop)
    (hr : ∀ R R', LabelledClause.Variant R R' → r R → r R')
    [Finite {d // r (ProgrammeExecution.residual (W.union X) (fun s => A s ∨ B s) d)}]
    (hinj : ¬ Set.InjOn (comparison hW)
      {c | r (ProgrammeExecution.residual (W.union (X.hide A)) B c)}) :
    #{d // r (ProgrammeExecution.residual (W.union X) (fun s => A s ∨ B s) d)} <
      #{c // r (ProgrammeExecution.residual (W.union (X.hide A)) B c)} := by
  have hmk := mk_staged_or (X := X) (B := B) hW r hr (fun _ => 0) fun _ => True
  have hiff := injOn_comparison_iff (X := X) (B := B) hW r hr (fun _ => 0) fun _ => True
  simp only [and_true] at hmk hiff
  rw [hmk]
  exact mk_direct_lt_staged (fun _ => Or.inl) hW r hr (hiff.not.1 hinj)

/-- **Theorem 6.8(2), counts refined by degree**, with no hypothesis on `A` and `B`. -/
theorem countsByDegree_eq_iff_or (hW : W.Avoids A) (nW : κ → ℕ) (nX : ι → ℕ)
    (r : LabelledClause Symbol → LabelledClause Symbol → Prop)
    (hr : ∀ R R' K, LabelledClause.Variant R R' → r R K → r R' K) :
    (∀ K n, #{c // r (ProgrammeExecution.residual (W.union (X.hide A)) B c) K ∧
        classDegree (W.union (X.hide A)) B (Sum.elim nW (classDegree X A nX)) c = n} =
        #{d // r (ProgrammeExecution.residual (W.union X) (fun s => A s ∨ B s) d) K ∧
          classDegree (W.union X) (fun s => A s ∨ B s) (Sum.elim nW nX) d = n}) ↔
      ∀ K n, Finite {d // r (ProgrammeExecution.residual (W.union X) (fun s => A s ∨ B s) d) K ∧
          classDegree (W.union X) (fun s => A s ∨ B s) (Sum.elim nW nX) d = n} →
        Set.InjOn (comparison hW)
          {c | r (ProgrammeExecution.residual (W.union (X.hide A)) B c) K ∧
            classDegree (W.union (X.hide A)) B (Sum.elim nW (classDegree X A nX)) c = n} := by
  have hmk : ∀ K n, #{c // r (ProgrammeExecution.residual (W.union (X.hide A)) B c) K ∧
        classDegree (W.union (X.hide A)) B (Sum.elim nW (classDegree X A nX)) c = n} =
      #{c // r (ProgrammeExecution.residual (W.union (X.hide A)) (fun s => A s ∨ B s) c) K ∧
        classDegree (W.union (X.hide A)) (fun s => A s ∨ B s)
          (Sum.elim nW (classDegree X A nX)) c = n} :=
    fun K n => mk_staged_or (X := X) (B := B) hW (r · K) (fun R R' h => hr R R' K h) _ (· = n)
  have hinj : ∀ K n, Set.InjOn (comparison hW)
        {c | r (ProgrammeExecution.residual (W.union (X.hide A)) B c) K ∧
          classDegree (W.union (X.hide A)) B (Sum.elim nW (classDegree X A nX)) c = n} ↔
      Set.InjOn (Programme.expansionClass X A W _ (fun _ => Or.inl))
        {c | r (ProgrammeExecution.residual (W.union (X.hide A)) (fun s => A s ∨ B s) c) K ∧
          classDegree (W.union (X.hide A)) (fun s => A s ∨ B s)
            (Sum.elim nW (classDegree X A nX)) c = n} :=
    fun K n => injOn_comparison_iff (X := X) (B := B) hW (r · K) (fun R R' h => hr R R' K h) _
      (· = n)
  simp only [hmk, hinj]
  exact countsByDegree_eq_iff (fun _ => Or.inl) hW nW nX r hr

/-- **Theorem 6.8(2): more staged classes than direct ones of a degree where `q` is not
injective**, with no hypothesis on `A` and `B`. -/
theorem mk_direct_lt_staged_degree_or (hW : W.Avoids A) (nW : κ → ℕ) (nX : ι → ℕ)
    (r : LabelledClause Symbol → Prop) (hr : ∀ R R', LabelledClause.Variant R R' → r R → r R')
    (n : ℕ)
    [Finite {d // r (ProgrammeExecution.residual (W.union X) (fun s => A s ∨ B s) d) ∧
      classDegree (W.union X) (fun s => A s ∨ B s) (Sum.elim nW nX) d = n}]
    (hinj : ¬ Set.InjOn (comparison hW)
      {c | r (ProgrammeExecution.residual (W.union (X.hide A)) B c) ∧
        classDegree (W.union (X.hide A)) B (Sum.elim nW (classDegree X A nX)) c = n}) :
    #{d // r (ProgrammeExecution.residual (W.union X) (fun s => A s ∨ B s) d) ∧
        classDegree (W.union X) (fun s => A s ∨ B s) (Sum.elim nW nX) d = n} <
      #{c // r (ProgrammeExecution.residual (W.union (X.hide A)) B c) ∧
        classDegree (W.union (X.hide A)) B (Sum.elim nW (classDegree X A nX)) c = n} := by
  rw [mk_staged_or (X := X) (B := B) hW r hr _ (· = n)]
  exact mk_direct_lt_staged_degree (fun _ => Or.inl) hW nW nX r hr n
    ((injOn_comparison_iff (X := X) (B := B) hW r hr _ (· = n)).not.1 hinj)

omit [DecidableEq Symbol] in
/-- `Rig_pub(A, A ∪ B)` is `Rig_pub(A, B)`: both ask about the labels with a symbol of `B` and
none of `A`. -/
theorem rigidPub_or_iff :
    Programme.RigidPub X A (fun s => A s ∨ B s) ↔ Programme.RigidPub X A B :=
  ⟨fun h c e u b hu hb hB hA => h c e u b hu hb (Or.inr hB) hA,
    fun h c e u b hu hb hB hA => h c e u b hu hb (hB.resolve_left hA) hA⟩

/-- **Theorem 6.8(3)**, with no hypothesis on `A` and `B`: `Rig_pub(A, B)` holds for `X` exactly
when `q` is injective for every `W` free of `A`. -/
theorem rigidPub_iff_or :
    Programme.RigidPub X A B ↔ ∀ (κ : Type u) (W : Programme κ Symbol) (hW : W.Avoids A),
      Function.Injective (comparison (X := X) (B := B) hW) := by
  rw [← rigidPub_or_iff, Programme.rigidPub_iff (fun _ => Or.inl)]
  refine forall_congr' fun κ => forall_congr' fun W => forall_congr' fun hW => ?_
  exact (Equiv.injective_comp (orClassEquiv hW) _).symm

/-- **Theorem 6.8(3), plain probes**, with no hypothesis on `A` and `B`: plain programmes `W` free
of `A` suffice to detect the failure of `Rig_pub(A, B)`. -/
theorem rigidPub_iff_embed_or :
    Programme.RigidPub X A B ↔ ∀ (κ : Type u) (P : κ → Clause Symbol)
      (hP : (Programme.embed P).Avoids A), Function.Injective (comparison (X := X) (B := B) hP) := by
  rw [← rigidPub_or_iff, Programme.rigidPub_iff_embed (fun _ => Or.inl)]
  refine forall_congr' fun κ => forall_congr' fun P => forall_congr' fun hP => ?_
  exact (Equiv.injective_comp (orClassEquiv hP) _).symm

/-- **Theorem 6.9(3), the second identity, graded by degree**, with no hypothesis on `A` and
`B`: when `W` is free of `A`, with the weights `μ(δ_κ)` and the degrees `n(δ_κ)` on the clauses
of `Y'`, the series of `(Y' + W)_B` and of `(X + W)_{A ∪ B}` have the same coefficient at every
degree `n` and labelled clause `R`. -/
theorem gradedWeightedExecution_union_hide_or (hW : W.Avoids A) (wX : ι → ℝ≥0∞) (wW : κ → ℝ≥0∞)
    (nX : ι → ℕ) (nW : κ → ℕ) (n : ℕ) (R : LabelledClause Symbol) :
    gradedWeightedExecution (W.union (X.hide A)) (Sum.elim wW (hiddenWeight X wX A))
        (Sum.elim nW (classDegree X A nX)) B n R =
      gradedWeightedExecution (W.union X) (Sum.elim wW wX) (Sum.elim nW nX)
        (fun s => A s ∨ B s) n R :=
  (gradedWeightedExecution_eq_of_accepted (accepted_union_hide_iff_or hW) _ _ n R).trans
    (gradedWeightedExecution_union_hide (fun _ => Or.inl) hW wX wW nX nW n R)

/-- **Theorem 6.9(3), the second identity**, summed over the degrees, with no hypothesis on `A`
and `B`: `μ((Y' + W)_B) = μ((X + W)_{A ∪ B})` at every labelled clause. -/
theorem weightedExecution_union_hide_or (hW : W.Avoids A) (wX : ι → ℝ≥0∞) (wW : κ → ℝ≥0∞)
    (R : LabelledClause Symbol) :
    weightedExecution (W.union (X.hide A)) (Sum.elim wW (hiddenWeight X wX A)) B R =
      weightedExecution (W.union X) (Sum.elim wW wX) (fun s => A s ∨ B s) R :=
  (weightedExecution_eq_of_accepted (accepted_union_hide_iff_or hW) _ R).trans
    (weightedExecution_union_hide (fun _ => Or.inl) hW wX wW R)

end Comparison

end Contraction
