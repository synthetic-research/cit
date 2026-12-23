import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.LabelledClasses

/-!
# Records count instances

The lemma "Records count instances" (LOG-152), being placed in Paper III (Logic) Section 5.6,
parts (1) and (2) as stated, on the series at 1 (Paper III (Logic) at main 1bc4e5e9, Definition
2.5 (LOG-005)), executed under closure (Definition 2.2 (LOG-002)), at the record focus `F_rec`
(`RecAccepts`; Theorem C, being placed in Paper III Section 3.3), and its part (3) for the
series as a consequence. Let `ρ` and `τ_j`, for `j` in a nonempty finite `J`, be series at 1,
and let `F_rec` accept `(ρ + Σ_j (τ_j M_j + rec(M_j)))_R` whenever each `M_j` is `∅` or `[nil]`
(the shift `[n]`, `n` other than the record symbol). Then there is one configuration `K₀`
without literals and free of records such that, among the accepted interactions of
`ρ + Σ_j τ_j` on `R`:

1. each one with an instance of a clause of some `τ_j` has the residual `K₀`, exactly one
   instance of a clause of each `τ_j`, and is a tree, and the weights of their classes add up to
   `1`;
2. the others have residuals that contain the record symbol, and together they give `rec(K₀)`:
   `ρ_R = rec(K₀)`;

and `(ρ + Σ_j τ_j E_j)_R = δ_{K₀ ∏_j E_j} + rec(K₀)` for configurations `E_j` without literals on
`R` (`recordsCount`).

* **The series `τ M`** (`Series.mulConfiguration`, `Series.mulConfiguration_one`,
  `Series.mulConfiguration_single`): each clause of `τ` multiplied by `M`, renamed apart, as in
  the paragraph before the lemma.
* **The labelled programme of `ρ + Σ_j τ_j`** (`labelledProgramme`, `countProgramme`,
  `countLabel`): the clauses of `ρ`, then those of each `τ_j` with the label `j`. With items added
  to the clauses of each `τ_j` it presents `ρ + Σ_j τ_j N_j` (`countProgramme_extend_presents`):
  with `[n]` at one label (`countProgramme_shift_presents`) and with `E_j`, renamed apart
  (`countItems`, `countProgramme_countItems_presents`).
* **The lemma** (`recordsCount`): parts (1) and (2) from `recordsCount_programme`, part (2) on
  the series by the classes of the left part of a sum (`tsum_left_eq_execution`), and the formula
  from `execution_extend_labelled`. The hypothesis is needed only for `m + 1` of the `2^m`
  families: `M = ∅`, and `[nil]` at one `j` for each `j` (`recordsCount_of_shifts`).
* **Part (3) from parts (1) and (2)** (`recordsCount_single`, `recordsCount_atomTest`): for one
  series `τ_1 = δ_Q`, `x_R = rec(L)` and `(x + δ_{Q E})_R = δ_{L E} + rec(L)`; for a test `x` on
  `a^{s.flip}`, whose clauses are not linked to each other, `x_a = lf(x)`
  (`Series.execution_eq_literalFree`), so `lf(x) = rec(L)`. This is the series part of
  `atomTest_formula` (in `ShapeTests.lean`) for any configuration `Q`, with the hypothesis at
  `M = ∅` and `M = [nil]` only. The description of the interactions as cappings is
  `atomTest_of_shape`.

The hypotheses that the clauses of the `τ_j` have literals and that the series are on an
interface `R` are not used.

Package declarations used: `Programme`, `Programme.series`, `Programme.Presents`,
`Programme.sum`, `Programme.execution`, `Programme.residual`, `Programme.classWeight`,
`Programme.residual_mk`, `Series.clauseProgramme`, `Series.clauseProgramme_presents`,
`Series.execution` (from `Series`); `Programme.Presents.execution_eq` (from `Presentation`);
`Programme.series_sumIndex` (from `Staging`); `Series.execution_add_inert` (from `Parts`);
`Series.single`, `Series.literalFree`, `Series.execution_eq_literalFree` (from `Scalars`);
`Programme.extend` (from `InertItems`); `RecAccepts`, `shift`, `shift_free`,
`noLiteralOn_recordSeries` (from `AtomTests`); `recordSeries`, `recordSeries_one` (from
`Records`); `labelCount`, `shiftItems`, `apart_shiftItems`, `recordsCount_programme`,
`execution_extend_labelled`, `tsum_left_eq_execution`, `execution_mk_rep`,
`Series.single_apply_self`, `Series.single_apply_of_ne` (from `LabelledClasses`); `Apart`,
`apart_nil`, `Configuration.exists_apart`, `Configuration.mk_mul_mk_of_apart`,
`Configuration.mk_out`, `Configuration.one_def`. Core declarations used: `Interaction.IsTree`,
`Interaction.resolvent`, `Execution.rep`, `Execution.rep_accepted`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax
open scoped ENNReal

universe u

variable {Sym : Type u}

/-! ## Series: `ρ + Σ_j τ_j` with labels -/

section Series

/-- **The series `τ M`** of the lemma "Records count instances" (LOG-152, being placed in Paper
III (Logic) Section 5.6): each clause of `τ` multiplied by the configuration `M`, renamed apart,
with its weight. -/
noncomputable def Series.mulConfiguration (τ : Series Sym) (M : Configuration Sym) :
    Series Sym :=
  fun D => ∑' E : {E : Configuration Sym // E * M = D}, τ E

theorem Series.mulConfiguration_one (τ : Series Sym) : τ.mulConfiguration 1 = τ := by
  funext D
  let i₀ : {E : Configuration Sym // E * 1 = D} := ⟨D, mul_one D⟩
  rw [Series.mulConfiguration, tsum_eq_single i₀ fun E hE =>
    absurd (Subtype.ext ((mul_one E.1).symm.trans E.2)) hE]

theorem Series.mulConfiguration_single (K M : Configuration Sym) (c : ℝ≥0∞) :
    (Series.single K c).mulConfiguration M = Series.single (K * M) c := by
  funext D
  rw [Series.mulConfiguration]
  by_cases hD : K * M = D
  · let i₀ : {E : Configuration Sym // E * M = D} := ⟨K, hD⟩
    rw [tsum_eq_single i₀ fun E hE =>
      Series.single_apply_of_ne c fun h => hE (Subtype.ext h)]
    show Series.single K c K = Series.single (K * M) c D
    rw [Series.single_apply_self, ← hD, Series.single_apply_self]
  · rw [Series.single_apply_of_ne c (Ne.symm hD)]
    exact tsum_eq_zero_iff.2 fun E =>
      Series.single_apply_of_ne c fun h => hD (h ▸ E.2)

/-- A sum over the clauses of a series of a function that vanishes off them is the sum over all
configurations. -/
theorem tsum_clauses (σ : Series Sym) (g : Configuration Sym → ℝ≥0∞)
    (hg : ∀ E, σ E = 0 → g E = 0) :
    ∑' E : {E : Configuration Sym // σ E ≠ 0}, g E.1 = ∑' E, g E :=
  tsum_subtype_eq_of_support_subset (s := {E | σ E ≠ 0}) fun E hE h0 => hE (hg E h0)

variable {J : Type u}

/-- The clauses of the series `τ_j`, each labelled by its `j`, with their weights. -/
noncomputable def labelledProgramme (τ : J → Series Sym) :
    Programme Sym (Σ j, {E : Configuration Sym // τ j E ≠ 0}) where
  clause p := Configuration.out p.2.1
  weight p := τ p.1 p.2.1

/-- The indices of `ρ + Σ_j τ_j`: the clauses of `ρ`, then the clauses of each `τ_j`. -/
abbrev CountIndex (ρ : Series Sym) (τ : J → Series Sym) : Type u :=
  {E : Configuration Sym // ρ E ≠ 0} ⊕ Σ j, {E : Configuration Sym // τ j E ≠ 0}

/-- The programme of `ρ + Σ_j τ_j` in which each instance remembers the series it comes from. -/
noncomputable def countProgramme (ρ : Series Sym) (τ : J → Series Sym) :
    Programme Sym (CountIndex ρ τ) :=
  ρ.clauseProgramme.sum (labelledProgramme τ)

/-- The label of an index: none for a clause of `ρ`, `j` for a clause of `τ_j`. -/
def countLabel (ρ : Series Sym) (τ : J → Series Sym) : CountIndex ρ τ → Option J :=
  Sum.elim (fun _ => none) fun p => some p.1

theorem countProgramme_weight_ne_zero (ρ : Series Sym) (τ : J → Series Sym) :
    ∀ i, (countProgramme ρ τ).weight i ≠ 0
  | Sum.inl E => E.2
  | Sum.inr p => p.2.2

/-- An interaction of `ρ + Σ_j τ_j` has no instance of a clause of any `τ_j` exactly when its
instances are all clauses of `ρ`. -/
theorem forall_labelCount_eq_zero_iff [DecidableEq J] (ρ : Series Sym) (τ : J → Series Sym)
    (δ : TranscendentalSyntax.Interaction (CountIndex ρ τ)) :
    (∀ j, labelCount (countLabel ρ τ) j δ = 0) ↔ δ.instances.countP Sum.isRight = 0 := by
  simp only [labelCount, List.countP_eq_zero, decide_eq_true_eq]
  constructor
  · intro h i hi hr
    obtain ⟨p, rfl⟩ : ∃ p, i = Sum.inr p := by
      cases i with
      | inl _ => simp at hr
      | inr p => exact ⟨p, rfl⟩
    exact h p.1 _ hi rfl
  · intro h j i hi hl
    cases i with
    | inl _ => simp [countLabel] at hl
    | inr p => exact h _ hi rfl

theorem Programme.extend_nil {I : Type*} (P : Programme Sym I) :
    P.extend (fun _ => []) = P := by
  cases P
  simp [Programme.extend]

/-- **The programme of `ρ + Σ_j τ_j` with items added** presents `ρ + Σ_j τ_j N_j`, when the
items added to the clauses of `ρ` are none and those added to a clause `E` of `τ_j` make it
`E N_j`. -/
theorem countProgramme_extend_presents [Fintype J] (ρ : Series Sym) (τ : J → Series Sym)
    (T : CountIndex ρ τ → Clause Sym) (N : J → Configuration Sym)
    (hT₀ : ∀ E, T (Sum.inl E) = [])
    (hT : ∀ j E, Configuration.mk (Configuration.out E.1 ++ T (Sum.inr ⟨j, E⟩)) = E.1 * N j) :
    ((countProgramme ρ τ).extend T).Presents (ρ + ∑ j, (τ j).mulConfiguration (N j)) := by
  rw [Programme.Presents, Programme.series_sumIndex]
  congr 1
  · have h : (⟨((countProgramme ρ τ).extend T).clause ∘ Sum.inl,
        ((countProgramme ρ τ).extend T).weight ∘ Sum.inl⟩ :
        Programme Sym {E : Configuration Sym // ρ E ≠ 0}) = ρ.clauseProgramme := by
      simp only [Programme.extend, countProgramme, Programme.sum, Series.clauseProgramme,
        Function.comp_def, Sum.elim_inl, hT₀, List.append_nil]
    rw [h]
    exact Series.clauseProgramme_presents _
  · funext D
    have hR : ∀ p : Σ j, {E : Configuration Sym // τ j E ≠ 0},
        Configuration.mk (Configuration.out p.2.1 ++ T (Sum.inr p)) = p.2.1 * N p.1 :=
      fun p => hT p.1 p.2
    change ∑' p : {p : Σ j, {E : Configuration Sym // τ j E ≠ 0} //
        Configuration.mk (Configuration.out p.2.1 ++ T (Sum.inr p)) = D}, τ p.1.1 p.1.2.1 =
      (∑ j, (τ j).mulConfiguration (N j)) D
    rw [Finset.sum_apply]
    have e₁ := (Equiv.subtypeEquivRight (p := fun p : Σ j, {E : Configuration Sym // τ j E ≠ 0} =>
      Configuration.mk (Configuration.out p.2.1 ++ T (Sum.inr p)) = D)
      (q := fun p => p.2.1 * N p.1 = D) fun p => by rw [hR p]).tsum_eq
      (fun p => τ p.1.1 p.1.2.1)
    refine e₁.trans ((tsum_subtype {p : Σ j, {E : Configuration Sym // τ j E ≠ 0} |
      p.2.1 * N p.1 = D} (fun p => τ p.1 p.2.1)).trans ?_)
    rw [tsum_sigma', tsum_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Series.mulConfiguration]
    refine Eq.trans ?_ (tsum_subtype {E : Configuration Sym | E * N j = D} (τ j)).symm
    rw [← tsum_clauses (τ j) ({E : Configuration Sym | E * N j = D}.indicator (τ j))
        fun E hE => by simp [hE]]
    exact tsum_congr fun E => rfl

/-- `ρ + Σ_j τ_j` is presented by its labelled programme. -/
theorem countProgramme_presents [Fintype J] (ρ : Series Sym) (τ : J → Series Sym) :
    (countProgramme ρ τ).Presents (ρ + ∑ j, τ j) := by
  have h := countProgramme_extend_presents ρ τ (fun _ => []) (fun _ => 1) (fun _ => rfl)
    fun j E => by rw [List.append_nil, Configuration.mk_out, mul_one]
  rw [Programme.extend_nil] at h
  simpa only [Series.mulConfiguration_one] using h

variable [DecidableEq Sym]

/-- `[nil]` at `j` alone, `∅` elsewhere. -/
def shiftAt [DecidableEq J] (n : Sym) (j : J) (j' : J) : Configuration Sym :=
  if j' = j then shift n else 1

omit [DecidableEq Sym] in
theorem mk_shiftItems {I : Type*} [DecidableEq J] (lab : I → Option J) (n : Sym) (j : J) (i : I) :
    Configuration.mk (shiftItems lab n j i) = if lab i = some j then shift n else 1 := by
  unfold shiftItems
  split_ifs <;> rfl

omit [DecidableEq Sym] in
/-- With `[nil]` added to the clauses of `τ_j` alone, the programme presents
`ρ + Σ_j' τ_j' M_j'` where `M_j = [nil]` and the other `M_j'` are `∅`. -/
theorem countProgramme_shift_presents [Fintype J] [DecidableEq J] (ρ : Series Sym)
    (τ : J → Series Sym) (n : Sym) (j : J) :
    ((countProgramme ρ τ).extend (shiftItems (countLabel ρ τ) n j)).Presents
      (ρ + ∑ j', (τ j').mulConfiguration (shiftAt n j j')) := by
  refine countProgramme_extend_presents ρ τ _ _ (fun E => ?_) fun j' E => ?_
  · simp [shiftItems, countLabel]
  · rw [← Configuration.mk_mul_mk_of_apart (apart_shiftItems _ n j _ _), Configuration.mk_out,
      mk_shiftItems]
    simp [countLabel, shiftAt]

omit [DecidableEq Sym] in
theorem sum_shiftAt_record [Fintype J] [DecidableEq J] (m n : Sym) (j : J) :
    ∑ j', recordSeries m (shiftAt n j j') = recordSeries m (shift n) := by
  simp only [shiftAt, apply_ite (recordSeries m), recordSeries_one]
  rw [Finset.sum_ite_eq']
  simp

end Series

/-! ## Items that multiply the clauses of each `τ_j` -/

section Items

variable [DecidableEq Sym]

/-- A list of the configuration `E` with no variable in common with the list `K`. -/
noncomputable def apartRep (K : Clause Sym) (E : Configuration Sym) : Clause Sym :=
  (Configuration.exists_apart (Configuration.out E) K).choose

omit [DecidableEq Sym] in
theorem mk_apartRep (K : Clause Sym) (E : Configuration Sym) :
    Configuration.mk (apartRep K E) = E :=
  (Configuration.exists_apart (Configuration.out E) K).choose_spec.1.trans
    (Configuration.mk_out E)

omit [DecidableEq Sym] in
theorem apart_apartRep (K : Clause Sym) (E : Configuration Sym) : Apart K (apartRep K E) :=
  (Configuration.exists_apart (Configuration.out E) K).choose_spec.2

variable {J : Type u}

/-- The items that multiply each clause of each `τ_j` by `E_j`, renamed apart. -/
noncomputable def countItems (ρ : Series Sym) (τ : J → Series Sym) (E : J → Configuration Sym) :
    CountIndex ρ τ → Clause Sym :=
  Sum.elim (fun _ => []) fun p => apartRep (Configuration.out p.2.1) (E p.1)

end Items

/-! ## The lemma -/

section Lemma

variable [DecidableEq Sym] {J : Type u}

omit [DecidableEq Sym] in
theorem mk_countItems (ρ : Series Sym) (τ : J → Series Sym) (E : J → Configuration Sym) :
    ∀ i, Configuration.mk (countItems ρ τ E i) = (countLabel ρ τ i).elim 1 E
  | Sum.inl _ => Configuration.one_def.symm
  | Sum.inr _ => mk_apartRep _ _

omit [DecidableEq Sym] in
theorem apart_countItems (ρ : Series Sym) (τ : J → Series Sym) (E : J → Configuration Sym) :
    ∀ i, Apart ((countProgramme ρ τ).clause i) (countItems ρ τ E i)
  | Sum.inl _ => (apart_nil _).symm
  | Sum.inr _ => apart_apartRep _ _

omit [DecidableEq Sym] in
theorem literal_countItems (ρ : Series Sym) (τ : J → Series Sym) {E : J → Configuration Sym}
    {R : Set Sym} (hE : ∀ j, (E j).Free R) :
    ∀ i b, Item.literal b ∈ countItems ρ τ E i → b.symbol ∉ R
  | Sum.inl _, _, hb => by simp [countItems] at hb
  | Sum.inr p, _, hb => by
    have hf : (Configuration.mk (apartRep (Configuration.out p.2.1) (E p.1))).Free R := by
      rw [mk_apartRep]
      exact hE p.1
    exact hf _ hb

omit [DecidableEq Sym] in
/-- With `E_j` added to each clause of `τ_j`, renamed apart, the labelled programme presents
`ρ + Σ_j τ_j E_j`. -/
theorem countProgramme_countItems_presents [Fintype J] (ρ : Series Sym) (τ : J → Series Sym)
    (E : J → Configuration Sym) :
    ((countProgramme ρ τ).extend (countItems ρ τ E)).Presents
      (ρ + ∑ j, (τ j).mulConfiguration (E j)) :=
  countProgramme_extend_presents ρ τ _ E (fun _ => rfl) fun j E' => by
    change Configuration.mk (Configuration.out E'.1 ++
      apartRep (Configuration.out E'.1) (E j)) = E'.1 * E j
    rw [← Configuration.mk_mul_mk_of_apart (apart_apartRep _ _), Configuration.mk_out,
      mk_apartRep]

/-- **The lemma "Records count instances" from `m + 1` shift families** (LOG-152, being placed in
Paper III (Logic) Section 5.6), parts (1) and (2), with the conclusions of `recordsCount`: the
hypothesis is needed only for the family `M = ∅` and, for each `j`, the family with `[nil]` at
`j` alone (`shiftAt`), `m + 1` families in place of the `2^m` of the statement. -/
theorem recordsCount_of_shifts [Fintype J] [DecidableEq J] [Nonempty J] {m n : Sym}
    (hn : n ≠ m) (ρ : Series Sym) (τ : J → Series Sym) (R : Set Sym)
    (h : ∀ M : J → Configuration Sym, (M = fun _ => 1) ∨ (∃ j, M = shiftAt n j) →
      RecAccepts m
        ((ρ + ∑ j, ((τ j).mulConfiguration (M j) + recordSeries m (M j))).execution R)) :
    ∃ K₀ : Configuration Sym, K₀.Free Set.univ ∧ K₀.RecordFree m ∧
      (∀ δ : TranscendentalSyntax.Interaction (CountIndex ρ τ),
        δ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed →
        (∃ j, labelCount (countLabel ρ τ) j δ ≠ 0) →
          Configuration.mk (δ.resolvent (countProgramme ρ τ).clause) = K₀ ∧
            (∀ j, labelCount (countLabel ρ τ) j δ = 1) ∧ δ.IsTree) ∧
      (∀ δ : TranscendentalSyntax.Interaction (CountIndex ρ τ),
        δ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed →
        (∀ j, labelCount (countLabel ρ τ) j δ = 0) →
          ¬ (Configuration.mk (δ.resolvent (countProgramme ρ τ).clause)).RecordFree m) ∧
      ∑' κ : {κ : Execution (countProgramme ρ τ).clause (· ∈ R) .closed //
        ∃ j, labelCount (countLabel ρ τ) j
          (Execution.rep (countProgramme ρ τ).clause (· ∈ R) .closed κ) ≠ 0},
          (countProgramme ρ τ).classWeight R κ = 1 ∧
      ρ.execution R = recordSeries m K₀ ∧
      ∀ E : J → Configuration Sym, (∀ j, (E j).Free R) →
        (ρ + ∑ j, (τ j).mulConfiguration (E j)).execution R =
          Series.single (K₀ * ∏ j, E j) 1 + recordSeries m K₀ := by
  have hsplit : ∀ M : J → Configuration Sym,
      ρ + ∑ j, ((τ j).mulConfiguration (M j) + recordSeries m (M j)) =
        (ρ + ∑ j, (τ j).mulConfiguration (M j)) + ∑ j, recordSeries m (M j) := fun M => by
    rw [Finset.sum_add_distrib, add_assoc]
  have h₀ : RecAccepts m ((countProgramme ρ τ).execution R) := by
    have h0 := h (fun _ => 1) (Or.inl rfl)
    rw [hsplit] at h0
    simp only [recordSeries_one, Finset.sum_const_zero, add_zero,
      Series.mulConfiguration_one] at h0
    rwa [(countProgramme_presents ρ τ).execution_eq R]
  have h₁ : ∀ j, RecAccepts m
      (((countProgramme ρ τ).extend (shiftItems (countLabel ρ τ) n j)).execution R +
        recordSeries m (shift n)) := fun j => by
    have h1 := h (shiftAt n j) (Or.inr ⟨j, rfl⟩)
    rw [hsplit, sum_shiftAt_record, Series.execution_add_inert _ _
      (noLiteralOn_recordSeries m (shift_free n) R)] at h1
    rwa [(countProgramme_shift_presents ρ τ n j).execution_eq R]
  obtain ⟨K₀, hK, hKr, h1, h2, hsum, hrec⟩ := recordsCount_programme (countLabel ρ τ) hn
    (countProgramme ρ τ) (countProgramme_weight_ne_zero ρ τ) (Classical.arbitrary J) R h₀ h₁
  have hlab : ∀ κ : Execution (countProgramme ρ τ).clause (· ∈ R) .closed,
      (∃ j, labelCount (countLabel ρ τ) j
        (Execution.rep (countProgramme ρ τ).clause (· ∈ R) .closed κ) ≠ 0) →
        (countProgramme ρ τ).residual R κ = K₀ ∧ ∀ j, labelCount (countLabel ρ τ) j
          (Execution.rep (countProgramme ρ τ).clause (· ∈ R) .closed κ) = 1 := fun κ hκ => by
    have hacc := Execution.rep_accepted (countProgramme ρ τ).clause (· ∈ R) .closed κ
    obtain ⟨hres, hone, -⟩ := h1 _ hacc hκ
    have h := Programme.residual_mk (P := countProgramme ρ τ) (R := R) hacc
    rw [execution_mk_rep] at h
    exact ⟨h.trans hres, hone⟩
  refine ⟨K₀, hK, hKr, h1, h2, hsum, ?_, fun E hE => ?_⟩
  swap
  · rw [← (countProgramme_countItems_presents ρ τ E).execution_eq R]
    exact execution_extend_labelled (countProgramme ρ τ) (countLabel ρ τ) R K₀ hlab hsum hrec
      (countItems ρ τ E) E (literal_countItems ρ τ hE) (apart_countItems ρ τ E)
      (mk_countItems ρ τ E)
  funext D
  rw [← congrFun hrec D, ← (Series.clauseProgramme_presents ρ).execution_eq R,
    ← tsum_left_eq_execution ρ.clauseProgramme (labelledProgramme τ) R D]
  exact (Equiv.subtypeEquivRight (p := fun κ : Execution (countProgramme ρ τ).clause (· ∈ R)
      .closed => (Execution.rep (countProgramme ρ τ).clause (· ∈ R) .closed κ).instances.countP
        Sum.isRight = 0 ∧ (countProgramme ρ τ).residual R κ = D)
    (q := fun κ => (∀ j, labelCount (countLabel ρ τ) j
      (Execution.rep (countProgramme ρ τ).clause (· ∈ R) .closed κ) = 0) ∧
        (countProgramme ρ τ).residual R κ = D)
    fun κ => and_congr (forall_labelCount_eq_zero_iff ρ τ _).symm Iff.rfl).tsum_eq
      fun κ => (countProgramme ρ τ).classWeight R κ.1

/-- **The lemma "Records count instances"** (LOG-152, being placed in Paper III (Logic) Section
5.6), parts (1) and (2). Let `ρ` and `τ_1, …, τ_m` (`m ≥ 1`, here a nonempty finite `J`) be
series at 1, and let `F_rec` (`RecAccepts`; Theorem C, being placed in Paper III (Logic) Section
3.3) accept `(ρ + Σ_j (τ_j M_j + rec(M_j)))_R` whenever each `M_j` is `∅` or `[nil]`
(`shift n`). Then there is one configuration `K₀` without literals and free of records such
that, among the accepted interactions of `ρ + Σ_j τ_j` on `R` (those of `countProgramme`):

1. each one with an instance of a clause of some `τ_j` has the residual `K₀`, exactly one
   instance of a clause of each `τ_j`, and is a tree; the weights of their classes add up to `1`;
2. the others have residuals that contain the record symbol, and together they give `rec(K₀)`:
   `ρ_R = rec(K₀)`.

Moreover `(ρ + Σ_j τ_j E_j)_R = δ_{K₀ ∏_j E_j} + rec(K₀)` for configurations `E_j` without
literals on `R`. The hypothesis is needed only for `m + 1` of the `2^m` families
(`recordsCount_of_shifts`). -/
theorem recordsCount [Fintype J] [DecidableEq J] [Nonempty J] {m n : Sym} (hn : n ≠ m)
    (ρ : Series Sym) (τ : J → Series Sym) (R : Set Sym)
    (h : ∀ M : J → Configuration Sym, (∀ j, M j = 1 ∨ M j = shift n) →
      RecAccepts m
        ((ρ + ∑ j, ((τ j).mulConfiguration (M j) + recordSeries m (M j))).execution R)) :
    ∃ K₀ : Configuration Sym, K₀.Free Set.univ ∧ K₀.RecordFree m ∧
      (∀ δ : TranscendentalSyntax.Interaction (CountIndex ρ τ),
        δ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed →
        (∃ j, labelCount (countLabel ρ τ) j δ ≠ 0) →
          Configuration.mk (δ.resolvent (countProgramme ρ τ).clause) = K₀ ∧
            (∀ j, labelCount (countLabel ρ τ) j δ = 1) ∧ δ.IsTree) ∧
      (∀ δ : TranscendentalSyntax.Interaction (CountIndex ρ τ),
        δ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed →
        (∀ j, labelCount (countLabel ρ τ) j δ = 0) →
          ¬ (Configuration.mk (δ.resolvent (countProgramme ρ τ).clause)).RecordFree m) ∧
      ∑' κ : {κ : Execution (countProgramme ρ τ).clause (· ∈ R) .closed //
        ∃ j, labelCount (countLabel ρ τ) j
          (Execution.rep (countProgramme ρ τ).clause (· ∈ R) .closed κ) ≠ 0},
          (countProgramme ρ τ).classWeight R κ = 1 ∧
      ρ.execution R = recordSeries m K₀ ∧
      ∀ E : J → Configuration Sym, (∀ j, (E j).Free R) →
        (ρ + ∑ j, (τ j).mulConfiguration (E j)).execution R =
          Series.single (K₀ * ∏ j, E j) 1 + recordSeries m K₀ := by
  refine recordsCount_of_shifts hn ρ τ R fun M hM => h M ?_
  rcases hM with rfl | ⟨j, rfl⟩
  · exact fun _ => Or.inl rfl
  · intro j'
    unfold shiftAt
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- **Part (3) of the lemma "Records count instances" from parts (1) and (2)** (LOG-152, being
placed in Paper III (Logic) Section 5.6), for one series `τ_1 = δ_Q` with any configuration `Q`:
if `F_rec` accepts `(x + δ_{Q M} + rec(M))_R` for `M = ∅` and `M = [nil]`, then `x_R = rec(L)`
for one configuration `L` without literals and free of records, and
`(x + δ_{Q E})_R = δ_{L E} + rec(L)` for every `E` without literals on `R`. -/
theorem recordsCount_single {m n : Sym} (hn : n ≠ m) (x : Series Sym) (Q : Configuration Sym)
    (R : Set Sym)
    (h : ∀ M : Configuration Sym, M = 1 ∨ M = shift n →
      RecAccepts m ((x + Series.single (Q * M) 1 + recordSeries m M).execution R)) :
    ∃ L : Configuration Sym, L.Free Set.univ ∧ L.RecordFree m ∧
      x.execution R = recordSeries m L ∧
      ∀ E : Configuration Sym, E.Free R →
        (x + Series.single (Q * E) 1).execution R =
          Series.single (L * E) 1 + recordSeries m L := by
  obtain ⟨L, hL, hLr, -, -, -, hx, hE⟩ := recordsCount (J := PUnit.{u + 1}) hn x
    (fun _ => Series.single Q 1) R fun M hM => by
      have h' := h (M PUnit.unit) (hM PUnit.unit)
      rw [Fintype.sum_unique, Series.mulConfiguration_single, ← add_assoc]
      exact h'
  refine ⟨L, hL, hLr, hx, fun E hE' => ?_⟩
  have h' := hE (fun _ => E) fun _ => hE'
  rw [Fintype.sum_unique, Series.mulConfiguration_single, Fintype.prod_unique] at h'
  exact h'

/-- **Part (3) of the lemma "Records count instances"** (LOG-152, being placed in Paper III
(Logic) Section 5.6) for a test `x` lying on `a^{s.flip}`, from parts (1) and (2): if `F_rec`
accepts `(x + δ_{Q M} + rec(M))_a` for `M = ∅` and `M = [nil]`, then `lf(x) = rec(L)` for one
configuration `L` without literals and free of records, and `(x + δ_{Q E})_a = δ_{E L} + rec(L)`
for every `E` without literals on `a`. `Q` is any configuration, not only a shape. -/
theorem recordsCount_atomTest {m n : Sym} (hn : n ≠ m) (a : Sym) (s : Sign) {x : Series Sym}
    (Q : Configuration Sym) (hxa : ∀ D, x D ≠ 0 → ∀ p ∈ D.heads, p = (s.flip, a))
    (h : ∀ M : Configuration Sym, M = 1 ∨ M = shift n →
      RecAccepts m ((x + Series.single (Q * M) 1 + recordSeries m M).execution {a})) :
    ∃ L : Configuration Sym, L.Free Set.univ ∧ L.RecordFree m ∧
      x.literalFree = recordSeries m L ∧
      ∀ E : Configuration Sym, E.Free {a} →
        (x + Series.single (Q * E) 1).execution {a} =
          Series.single (E * L) 1 + recordSeries m L := by
  obtain ⟨L, hL, hLr, hx, hE⟩ := recordsCount_single hn x Q {a} h
  refine ⟨L, hL, hLr, ?_, fun E hE' => by rw [hE E hE', mul_comm]⟩
  rw [← hx]
  exact (Series.execution_eq_literalFree (fun E hE p hp => by rw [hxa E hE p hp]; rfl)
    fun E E' hE hE' p hp p' hp' _ => by rw [hxa E hE p hp, hxa E' hE' p' hp']).symm

end Lemma

end Contraction.AtOne
