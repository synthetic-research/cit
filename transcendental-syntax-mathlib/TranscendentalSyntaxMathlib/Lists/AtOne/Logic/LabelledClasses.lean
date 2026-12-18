import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.AtomTests
import TranscendentalSyntaxMathlib.Lists.AtOne.InertItems
import TranscendentalSyntaxMathlib.Lists.AtOne.InstanceCounts
import TranscendentalSyntaxMathlib.Lists.AtOne.ProgrammeSums

/-!
# Classes with labelled instances at the record focus

Parts (1) and (2) of the lemma "Records count instances" (LOG-152), being placed in Paper III
(Logic) Section 5.6, for programmes on the series at 1 (Paper III (Logic) at main 1bc4e5e9,
Definition 2.5 (LOG-005)), executed under closure (Definition 2.2 (LOG-002)), at the record focus
`F_rec` (Theorem C, being placed in Paper III Section 3.3). Some indices of a programme carry a
label `j`, and `labelCount lab j δ` counts the instances of label `j` in an interaction `δ`.
`RecordsCount.lean` reads these results on the series `ρ + Σ_j τ_j` as the lemma states them.

* **The record bookkeeping with several labels** (`recAccepts_bookkeeping_labelled`). Let
  classes with weights other than `0` have residuals `R_i` and `k_{ij}` instances of label `j`.
  If `F_rec` accepts `Σ_i w_i δ_{R_i}` and, for each label `j`, `Σ_i w_i δ_{R_i [n]^{k_{ij}}} +
  rec([n])`, then the classes with a labelled instance have one residual `K₀`, without literals
  and free of records, and exactly one instance of each label, and their weights add up to `1`;
  the other classes have residuals with records, adding up to `rec(K₀)`. Only `M = ∅` and the
  families with `[nil]` at one label are used: `m + 1` of the `2^m` families of the lemma. This
  extends `recAccepts_bookkeeping` (one label, every class labelled).
* **Labels** (`labelCount`, `shiftItems`, `countP_rep`, `labelCount_rep`, `labelCount_cover`):
  isomorphic interactions have as many instances of each label, and the cover of degree `d` has
  `d` times as many.
* **The lemma for programmes** (`execution_extend_shiftItems`, `recordsCount_programme`). With
  `[n]` added to the indices of label `j`, the execution is the class series in which each
  residual is multiplied by `[n]` once for each instance of label `j` (from
  `Programme.execution_extend`). Parts (1) and (2) follow for programmes; an interaction with a
  labelled instance is a tree, since a link that is not a bridge would give an accepted double
  cover with two instances of each label.
* **Items for each label** (`prod_map_elim`, `execution_extend_labelled`): under the conclusions
  of the lemma, adding to each instance of label `j` items that make `E_j` gives the execution
  `δ_{K₀ ∏_j E_j} + rec(K₀)`.
* **Relabelling** (`InstanceIso.reindex`, `InstanceIso.unreindex`, `InstanceIso.reindexEquiv`,
  `InstanceIso.autCard_reindex`): along an injective relabelling of the indices, isomorphisms on
  the instances, and so the numbers of automorphisms, are the same.
* **The left part of a sum** (`leftClass`, `leftClassEquiv`, `tsum_left_eq_execution`): the
  classes of `P.sum Q` without an instance from `Q` are the classes of `P`, with the same residuals
  and weights, so together they give `P`'s execution.

Core declarations used: `Interaction.reindex`, `Interaction.reindex_instances`,
`Interaction.cover`, `Interaction.Accepted.cover`, `Interaction.IsTree`,
`Interaction.Isomorphic.refl`, `Interaction.resolvent`, `Execution.mk`, `Execution.rep`,
`Execution.rep_accepted`, `Execution.mk_out`, `Execution.mk_eq_mk_iff`,
`Execution.isomorphic_rep`. Package declarations used: `InstanceIso`, `InstanceIso.ext`,
`InstanceIso.autCard`, `isomorphic_iff_nonempty_instanceIso`, `linksAtInstances_of_admissible`,
`groupoidWeight`, `interactionWeight`; `Programme`, `Programme.sum`, `Programme.residual`,
`Programme.classWeight`, `Programme.residual_mk`, `Programme.classWeight_mk`,
`Programme.execution_apply` (from `Series`); `coarseClass`, `residual_coarseClass`,
`accepted_reindex_closed_iff` (from `Presentation`); `Programme.extend`,
`Programme.addedProduct`, `Programme.execution_extend` (from `InertItems`); `RecAccepts`,
`classSeries`, `le_classSeries`, `shift`, `shift_free`, `shift_recordFree`,
`exists_mul_shift_pow`, `recordSeries_injective`, `recordSeries_apply_of_recordFree`,
`single_apply_of_not_recordFree`, `eq_or_eq_record_of_ne_zero`, `Configuration.length`,
`Configuration.length_mul`, `Configuration.length_pow`, `Configuration.recordFree_pow`,
`Configuration.mk_symbol_cons_ne_record` (from `AtomTests`); `recordSeries`, `recordSeries_mul`,
`Configuration.recordFree_mul` (from `Records`); `prod_map_ite_countP`, `countP_instances_eq`,
`countP_cover` (from `ShapeTests`); `Apart`, `Configuration.one_def`, `Configuration.free_mul`,
`Series.single`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax
open scoped ENNReal

universe u v

variable {Sym : Type u}

/-! ## The bookkeeping of records with several labels -/

section Bookkeeping

theorem length_shift (n : Sym) : (shift n).length = 1 := rfl

theorem mul_shift_pow_ne_self (n : Sym) (K : Configuration Sym) {k : ℕ} (hk : k ≠ 0) :
    K * shift n ^ k ≠ K := by
  intro h
  have := congrArg Configuration.length h
  rw [Configuration.length_mul, Configuration.length_pow, length_shift] at this
  omega

theorem eq_one_of_mul_shift_pow_eq (n : Sym) (K : Configuration Sym) {k : ℕ}
    (h : K * shift n ^ k = K * shift n) : k = 1 := by
  have := congrArg Configuration.length h
  rw [Configuration.length_mul, Configuration.length_mul, Configuration.length_pow,
    length_shift] at this
  omega

/-- The weight of an accepted scalar at a configuration free of records is that of its
configuration. -/
theorem accepted_apply_of_recordFree (m : Sym) {K D : Configuration Sym} (hK : K.Free Set.univ)
    (hD : D.RecordFree m) :
    (Series.single K 1 + recordSeries m K) D = Series.single K 1 D := by
  rw [Pi.add_apply, recordSeries_apply_of_recordFree m hK hD, add_zero]

theorem eq_of_accepted_apply_ne_zero (m : Sym) {K D : Configuration Sym} (hK : K.Free Set.univ)
    (hD : D.RecordFree m) (h : (Series.single K 1 + recordSeries m K) D ≠ 0) : D = K := by
  rw [accepted_apply_of_recordFree m hK hD] at h
  by_contra hne
  exact h (by simp [Series.single, hne])

/-- **The record bookkeeping of the lemma "Records count instances"** (LOG-152, being placed in
Paper III (Logic) Section 5.6), for classes with several labels. Let classes `i`, with weights
`w i ≠ 0` and residuals `R i`, have `k i j` instances of label `j`. Let `F_rec` accept the
outcome `Σ_i w_i δ_{R_i}` and, for each label `j`, the outcome
`Σ_i w_i δ_{R_i [n]^{k i j}} + rec([n])` in which each instance of label `j` carries the shift
`[n]`. Then there is a configuration `K₀` without literals and free of records such that the
classes with an instance of some label have the residual `K₀` and exactly one instance of each
label, with weights adding up to `1`, and the other classes have residuals that are not free of
records and add up to `rec(K₀)`. -/
theorem recAccepts_bookkeeping_labelled {m n : Sym} (hn : n ≠ m) {ι J : Type*} (j₀ : J)
    (w : ι → ℝ≥0∞) (hw : ∀ i, w i ≠ 0) (R : ι → Configuration Sym) (k : ι → J → ℕ)
    (h₀ : RecAccepts m (fun D => ∑' i : {i // R i = D}, w i))
    (h₁ : ∀ j, RecAccepts m
      (classSeries w R (fun i => k i j) (shift n) + recordSeries m (shift n))) :
    ∃ K₀ : Configuration Sym, K₀.Free Set.univ ∧ K₀.RecordFree m ∧
      (∀ i, (∃ j, k i j ≠ 0) → R i = K₀ ∧ ∀ j, k i j = 1) ∧
      (∀ i, (∀ j, k i j = 0) → ¬ (R i).RecordFree m) ∧
      ∑' i : {i // ∃ j, k i j ≠ 0}, w i = 1 ∧
      (fun D => ∑' i : {i // (∀ j, k i j = 0) ∧ R i = D}, w i) = recordSeries m K₀ := by
  classical
  obtain ⟨K₀, hK₀, hK₀r, hs₀⟩ := h₀
  choose K hK hKr hs using h₁
  have hN : (shift n).Free Set.univ := shift_free n
  have hNr : (shift n).RecordFree m := shift_recordFree hn
  have hpos : ∀ {a b : ℝ≥0∞}, a ≠ 0 → a ≤ b → b ≠ 0 := fun ha hab =>
    ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 ha) hab)
  have hle₀ : ∀ i, w i ≤ ∑' i' : {i' // R i' = R i}, w i' := fun i =>
    le_tsum (fun i' : {i' // R i' = R i} => w i'.1) ⟨i, rfl⟩
  -- The residuals of the labelled classes are free of records: `[n]` makes the others mixed.
  have hRj : ∀ i j, k i j ≠ 0 → (R i).RecordFree m := by
    intro i j hij
    have hle := le_classSeries w R (fun i => k i j) (shift n) i
    have hp : (classSeries w R (fun i => k i j) (shift n) + recordSeries m (shift n))
        (R i * shift n ^ k i j) ≠ 0 := by
      rw [Pi.add_apply]
      exact hpos (hw i) (hle.trans le_self_add)
    rw [hs j] at hp
    rcases eq_or_eq_record_of_ne_zero m hp with h | ⟨c, -, h⟩
    · exact ((Configuration.recordFree_mul m).1 (h ▸ hKr j)).1
    · obtain ⟨L, hL⟩ := exists_mul_shift_pow n (R i) hij
      exact (Configuration.mk_symbol_cons_ne_record m n L c (hL ▸ h)).elim
  have hRl : ∀ i, (∃ j, k i j ≠ 0) → (R i).RecordFree m := fun i ⟨j, hj⟩ => hRj i j hj
  have hRM : ∀ i j, (∃ j, k i j ≠ 0) → (R i * shift n ^ k i j).RecordFree m :=
    fun i j hi => (Configuration.recordFree_mul m).2
      ⟨hRl i hi, Configuration.recordFree_pow m hNr _⟩
  -- At a configuration that is not free of records, the shifts do not move the classes.
  have hsame : ∀ j D, ¬ D.RecordFree m → ∀ i, R i * shift n ^ k i j = D ↔ R i = D := by
    intro j D hD i
    by_cases hi : ∃ j, k i j ≠ 0
    · exact ⟨fun h => absurd (h ▸ hRM i j hi) hD, fun h => absurd (h ▸ hRl i hi) hD⟩
    · simp only [not_exists, not_not] at hi
      rw [hi j, pow_zero, mul_one]
  have hS : ∀ j D, ¬ D.RecordFree m →
      classSeries w R (fun i => k i j) (shift n) D = ∑' i : {i // R i = D}, w i :=
    fun j D hD => (Equiv.subtypeEquivRight (hsame j D hD)).tsum_eq fun i => w i.1
  -- Records: `K j = K₀ [n]`.
  have hnr₀ : ∀ D, ¬ D.RecordFree m → ∑' i : {i // R i = D}, w i = recordSeries m K₀ D := by
    intro D hD
    have h := congrFun hs₀ D
    rw [Pi.add_apply, single_apply_of_not_recordFree m hK₀r hD, zero_add] at h
    exact h
  have hKeq : ∀ j, K j = K₀ * shift n := by
    intro j
    apply recordSeries_injective m
    rw [recordSeries_mul]
    funext D
    by_cases hD : D.RecordFree m
    · rw [Pi.add_apply, recordSeries_apply_of_recordFree m (hK j) hD,
        recordSeries_apply_of_recordFree m hK₀ hD, recordSeries_apply_of_recordFree m hN hD,
        add_zero]
    · have h := congrFun (hs j) D
      simp only [Pi.add_apply] at h
      rw [single_apply_of_not_recordFree m (hKr j) hD, zero_add, hS j D hD, hnr₀ D hD] at h
      rw [Pi.add_apply, ← h]
  -- The values of the outcomes at the configurations free of records.
  have hrf₀ : ∀ D, D.RecordFree m → ∑' i : {i // R i = D}, w i = Series.single K₀ 1 D := by
    intro D hD
    have h := congrFun hs₀ D
    rwa [accepted_apply_of_recordFree m hK₀ hD] at h
  have hrf : ∀ j D, D.RecordFree m →
      classSeries w R (fun i => k i j) (shift n) D = Series.single (K₀ * shift n) 1 D := by
    intro j D hD
    have h := congrFun (hs j) D
    simp only [Pi.add_apply] at h
    rw [recordSeries_apply_of_recordFree m hN hD, add_zero, ← Pi.add_apply, hKeq j,
      accepted_apply_of_recordFree m (Configuration.free_mul.2 ⟨hK₀, hN⟩) hD] at h
    exact h
  -- The classes without a labelled instance have residuals that are not free of records.
  have hunl : ∀ i, (∀ j, k i j = 0) → ¬ (R i).RecordFree m := by
    intro i hi hRi
    have hRK : R i = K₀ := eq_of_accepted_apply_ne_zero m hK₀ hRi (by
      rw [← hs₀]
      exact hpos (hw i) (hle₀ i))
    have hle := le_classSeries w R (fun i => k i j₀) (shift n) i
    rw [hi j₀, pow_zero, mul_one, hRK, hrf j₀ K₀ hK₀r] at hle
    have h0 : Series.single (K₀ * shift n) 1 K₀ = 0 := by
      have hne : K₀ ≠ K₀ * shift n := fun h => mul_shift_pow_ne_self n K₀ one_ne_zero
        (by rw [pow_one]; exact h.symm)
      simp [Series.single, hne]
    exact hw i (nonpos_iff_eq_zero.1 (h0 ▸ hle))
  -- The labelled classes have the residual `K₀`.
  have hlab : ∀ i, (∃ j, k i j ≠ 0) → R i = K₀ := fun i hi =>
    eq_of_accepted_apply_ne_zero m hK₀ (hRl i hi) (by
      rw [← hs₀]
      exact hpos (hw i) (hle₀ i))
  refine ⟨K₀, hK₀, hK₀r, fun i hi => ⟨hlab i hi, fun j => ?_⟩, hunl, ?_, ?_⟩
  · -- One instance of each label.
    by_contra hk1
    have hle := le_classSeries w R (fun i => k i j) (shift n) i
    rw [hlab i hi, hrf j _ (by rw [← hlab i hi]; exact hRM i j hi)] at hle
    have hne : K₀ * shift n ^ k i j ≠ K₀ * shift n := fun h =>
      hk1 (eq_one_of_mul_shift_pow_eq n K₀ h)
    have h0 : Series.single (K₀ * shift n) 1 (K₀ * shift n ^ k i j) = 0 := by
      simp [Series.single, hne]
    exact hw i (nonpos_iff_eq_zero.1 (h0 ▸ hle))
  · -- The weights of the labelled classes add up to `1`.
    have h := hrf₀ K₀ hK₀r
    have h1 : Series.single K₀ 1 K₀ = 1 := by simp [Series.single]
    rw [h1] at h
    rw [← h]
    refine (Equiv.subtypeEquivRight (p := fun i => ∃ j, k i j ≠ 0) (q := fun i => R i = K₀)
      fun i => ⟨fun hi => hlab i hi, fun hi => ?_⟩).tsum_eq fun i => w i.1
    by_contra hno
    simp only [not_exists, not_not] at hno
    exact hunl i hno (hi ▸ hK₀r)
  · -- The others add up to `rec(K₀)`.
    funext D
    by_cases hD : D.RecordFree m
    · rw [recordSeries_apply_of_recordFree m hK₀ hD]
      exact tsum_eq_zero_iff.2 fun i => absurd (by rw [i.2.2]; exact hD) (hunl i.1 i.2.1)
    · rw [← hnr₀ D hD]
      refine (Equiv.subtypeEquivRight (p := fun i => (∀ j, k i j = 0) ∧ R i = D)
        (q := fun i => R i = D) fun i => ⟨fun hi => hi.2, fun hi => ⟨fun j => ?_, hi⟩⟩).tsum_eq
        fun i => w i.1
      by_contra hij
      exact hD (hi ▸ hRj i j hij)

end Bookkeeping

/-! ## Labelled instances and their shifts -/

section Labels

variable {I J : Type*} [DecidableEq J] (lab : I → Option J)

/-- The number of instances of an interaction whose index has the label `j`. -/
def labelCount (j : J) (δ : TranscendentalSyntax.Interaction I) : ℕ :=
  δ.instances.countP fun i => decide (lab i = some j)

/-- The shift `[n]` added to the list of each index with the label `j`. -/
def shiftItems (n : Sym) (j : J) (i : I) : Clause Sym :=
  if lab i = some j then [.term (.symbol n)] else []

theorem prod_map_shiftItems (n : Sym) (j : J) (δ : TranscendentalSyntax.Interaction I) :
    (δ.instances.map fun i => Configuration.mk (shiftItems lab n j i)).prod =
      shift n ^ labelCount lab j δ := by
  rw [labelCount, ← prod_map_ite_countP]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  by_cases h : lab i = some j
  · simp [shiftItems, h, shift]
  · simp [shiftItems, h, Configuration.one_def]

theorem literal_shiftItems {n : Sym} {j : J} {R : Set Sym} :
    ∀ i b, Item.literal b ∈ shiftItems (Sym := Sym) lab n j i → b.symbol ∉ R := by
  intro i b hb
  unfold shiftItems at hb
  split_ifs at hb <;> simp at hb

theorem apart_shiftItems (n : Sym) (j : J) (L : Clause Sym) (i : I) :
    Apart L (shiftItems lab n j i) := by
  intro v _ hv
  obtain ⟨e, he, hve⟩ := hv
  unfold shiftItems at he
  split_ifs at he
  · simp only [List.mem_singleton] at he
    subst he
    simp [Item.vars, Term.vars] at hve
  · simp at he

/-- Isomorphic interactions have as many instances of each label. -/
theorem labelCount_eq_of_instanceIso (j : J) {δ δ' : TranscendentalSyntax.Interaction I}
    (f : InstanceIso δ δ') : labelCount lab j δ' = labelCount lab j δ :=
  countP_instances_eq _ f

/-- The cover of degree `d` has `d` times as many instances of each label. -/
theorem labelCount_cover (j : J) (δ : TranscendentalSyntax.Interaction I) (l₀ : Link) (d : ℕ) :
    labelCount lab j (δ.cover l₀ d) = d * labelCount lab j δ :=
  countP_cover _ δ l₀ d

variable {lab}

/-- An accepted interaction has as many instances of each kind as the representative of its
class. -/
theorem labelCount_rep {P : I → Clause Sym} {R : Set Sym}
    {δ : TranscendentalSyntax.Interaction I} (h : δ.Accepted P (· ∈ R) .closed) (j : J) :
    labelCount lab j (Execution.rep P (· ∈ R) .closed (Execution.mk P (· ∈ R) .closed δ h)) =
      labelCount lab j δ :=
  countP_rep _ h

end Labels

/-! ## The lemma for programmes -/

section Programmes

variable {I J : Type*} [DecidableEq J] (lab : I → Option J) [DecidableEq Sym]

omit [DecidableEq Sym] in
/-- Every class of a programme whose weights are not `0` has a weight other than `0`. -/
theorem Programme.classWeight_ne_zero {P : Programme Sym I} (hw : ∀ i, P.weight i ≠ 0)
    {R : Set Sym} (κ : Execution P.clause (· ∈ R) .closed) : P.classWeight R κ ≠ 0 := by
  rw [Programme.classWeight, groupoidWeight, Ne, ENNReal.div_eq_zero_iff, not_or]
  refine ⟨fun h0 => ?_, ENNReal.natCast_ne_top _⟩
  rw [interactionWeight, List.prod_eq_zero_iff] at h0
  obtain ⟨i, -, hi⟩ := List.mem_map.1 h0
  exact hw i hi

/-- **Shifting the instances of one label**: with `[n]` added to the list of each index with the
label `j`, the execution is the sum over the classes of the programme, each with its residual
times `[n]` once for each instance of label `j`. -/
theorem execution_extend_shiftItems (P : Programme Sym I) (R : Set Sym) (n : Sym) (j : J) :
    (P.extend (shiftItems lab n j)).execution R =
      classSeries (P.classWeight R) (P.residual R)
        (fun κ => labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ)) (shift n) := by
  funext D
  rw [Programme.execution_extend (literal_shiftItems lab) (fun i => apart_shiftItems lab n j _ i) D,
    classSeries]
  exact (Equiv.subtypeEquivRight
    (p := fun κ => P.residual R κ * P.addedProduct R (shiftItems lab n j) κ = D)
    (q := fun κ => P.residual R κ *
      shift n ^ labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) = D)
    fun κ => by rw [Programme.addedProduct, prod_map_shiftItems]).tsum_eq
    fun κ => P.classWeight R κ.1

/-- **The lemma "Records count instances"** (LOG-152, being placed in Paper III (Logic) Section
5.6), parts (1) and (2), for programmes. Let a programme have weights other than `0`, and let
some of its indices carry labels `j`. Suppose that `F_rec`
accepts its execution on `R`, and, for each label `j`, the execution with the shift `[n]` added
to the indices of label `j`, together with `rec([n])`. Then there is a configuration `K₀` without
literals and free of records such that:
* every accepted interaction with an instance of some label has the residual `K₀`, exactly one
  instance of each label, and is a tree; the classes of these have weights adding up to `1`;
* every accepted interaction without a labelled instance has a residual that is not free of
  records, and their classes add up to `rec(K₀)`. -/
theorem recordsCount_programme {m n : Sym} (hn : n ≠ m) (P : Programme Sym I)
    (hw : ∀ i, P.weight i ≠ 0) (j₀ : J) (R : Set Sym)
    (h₀ : RecAccepts m (P.execution R))
    (h₁ : ∀ j, RecAccepts m
      ((P.extend (shiftItems lab n j)).execution R + recordSeries m (shift n))) :
    ∃ K₀ : Configuration Sym, K₀.Free Set.univ ∧ K₀.RecordFree m ∧
      (∀ δ : TranscendentalSyntax.Interaction I, δ.Accepted P.clause (· ∈ R) .closed →
        (∃ j, labelCount lab j δ ≠ 0) →
          Configuration.mk (δ.resolvent P.clause) = K₀ ∧ (∀ j, labelCount lab j δ = 1) ∧
            δ.IsTree) ∧
      (∀ δ : TranscendentalSyntax.Interaction I, δ.Accepted P.clause (· ∈ R) .closed →
        (∀ j, labelCount lab j δ = 0) →
          ¬ (Configuration.mk (δ.resolvent P.clause)).RecordFree m) ∧
      ∑' κ : {κ : Execution P.clause (· ∈ R) .closed //
        ∃ j, labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) ≠ 0},
          P.classWeight R κ = 1 ∧
      (fun D => ∑' κ : {κ : Execution P.clause (· ∈ R) .closed //
        (∀ j, labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) = 0) ∧
          P.residual R κ = D}, P.classWeight R κ) = recordSeries m K₀ := by
  have h₁' : ∀ j, RecAccepts m (classSeries (P.classWeight R) (P.residual R)
      (fun κ => labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ)) (shift n) +
        recordSeries m (shift n)) := fun j => by
    rw [← execution_extend_shiftItems]
    exact h₁ j
  obtain ⟨K₀, hK₀, hK₀r, hlab, hunl, hsum, hrec⟩ := recAccepts_bookkeeping_labelled hn j₀
    (P.classWeight R) (Programme.classWeight_ne_zero hw) (P.residual R)
    (fun κ j => labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ)) h₀ h₁'
  have hcount : ∀ δ : TranscendentalSyntax.Interaction I, δ.Accepted P.clause (· ∈ R) .closed →
      (∃ j, labelCount lab j δ ≠ 0) →
        Configuration.mk (δ.resolvent P.clause) = K₀ ∧ ∀ j, labelCount lab j δ = 1 := by
    intro δ h hδ
    have hκ := hlab (Execution.mk P.clause (· ∈ R) .closed δ h)
      (by simpa only [labelCount_rep h] using hδ)
    rw [Programme.residual_mk h] at hκ
    exact ⟨hκ.1, fun j => (labelCount_rep h j).symm.trans (hκ.2 j)⟩
  refine ⟨K₀, hK₀, hK₀r, fun δ h hδ => ⟨(hcount δ h hδ).1, (hcount δ h hδ).2, ?_⟩,
    fun δ h hδ => ?_, hsum, hrec⟩
  · -- A link that is not a bridge would give a double cover with two instances of each label.
    intro l₀ hl₀
    by_contra hb
    obtain ⟨j, hj⟩ := hδ
    have h2 := h.cover hl₀ hb (n := 2) (by norm_num)
    have e₂ := (hcount _ h2 ⟨j, by rw [labelCount_cover, (hcount δ h ⟨j, hj⟩).2 j]; norm_num⟩).2 j
    rw [labelCount_cover, (hcount δ h ⟨j, hj⟩).2 j] at e₂
    omega
  · have hκ := hunl (Execution.mk P.clause (· ∈ R) .closed δ h)
      (fun j => (labelCount_rep h j).trans (hδ j))
    rwa [Programme.residual_mk h] at hκ

end Programmes

/-! ## The execution with each `τ_j` multiplied by `E_j` -/

section Formula

variable [DecidableEq Sym]

omit [DecidableEq Sym] in
theorem Series.single_apply_self (K : Configuration Sym) (c : ℝ≥0∞) :
    Series.single K c K = c := by
  simp [Series.single]

omit [DecidableEq Sym] in
theorem Series.single_apply_of_ne {K D : Configuration Sym} (c : ℝ≥0∞) (h : D ≠ K) :
    Series.single K c D = 0 := by
  simp [Series.single, h]

theorem prod_map_elim {I J M : Type*} [CommMonoid M] [Fintype J] [DecidableEq J]
    (lab : I → Option J) (E : J → M) (l : List I) :
    (l.map fun i => (lab i).elim 1 E).prod =
      ∏ j, E j ^ l.countP (fun i => decide (lab i = some j)) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp only [List.countP_cons, pow_add, Finset.prod_mul_distrib]
    rw [mul_comm]
    congr 1
    cases h : lab i with
    | none => simp
    | some j₀ => simp [Finset.prod_ite_eq]

theorem tsum_subtype_ite {α : Type*} (p : α → Prop) [DecidablePred p] (f : α → ℝ≥0∞) :
    ∑' x : {x // p x}, f x = ∑' x, if p x then f x else 0 :=
  (tsum_subtype {x | p x} f).trans (tsum_congr fun _ => Set.indicator_apply _ _ _)

/-- **The execution of a labelled programme with items added**, from the conclusions of the
lemma "Records count instances" (LOG-152, being placed in Paper III (Logic) Section 5.6): when
the labelled classes have the residual `K₀`, one instance of each label and total weight `1`,
and the others give `rec(K₀)`, adding to each instance of label `j` items that make the
configuration `E_j`, with no literal on `R` and no variable in common with its list, gives
`δ_{K₀ ∏_j E_j} + rec(K₀)`. -/
theorem execution_extend_labelled {I J : Type*} [Fintype J] [DecidableEq J] {m : Sym}
    (P : Programme Sym I) (lab : I → Option J) (R : Set Sym) (K₀ : Configuration Sym)
    (hlab : ∀ κ : Execution P.clause (· ∈ R) .closed,
      (∃ j, labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) ≠ 0) →
        P.residual R κ = K₀ ∧ ∀ j, labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) = 1)
    (hsum : ∑' κ : {κ : Execution P.clause (· ∈ R) .closed //
      ∃ j, labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) ≠ 0},
        P.classWeight R κ = 1)
    (hrec : (fun D => ∑' κ : {κ : Execution P.clause (· ∈ R) .closed //
      (∀ j, labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) = 0) ∧
        P.residual R κ = D}, P.classWeight R κ) = recordSeries m K₀)
    (T : I → Clause Sym) (E : J → Configuration Sym)
    (hT : ∀ i b, Item.literal b ∈ T i → b.symbol ∉ R) (hap : ∀ i, Apart (P.clause i) (T i))
    (hTE : ∀ i, Configuration.mk (T i) = (lab i).elim 1 E) :
    (P.extend T).execution R = Series.single (K₀ * ∏ j, E j) 1 + recordSeries m K₀ := by
  classical
  funext D
  rw [Programme.execution_extend hT hap D, Pi.add_apply]
  have hadd : ∀ κ, P.addedProduct R T κ =
      ∏ j, E j ^ labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) := fun κ => by
    rw [Programme.addedProduct]
    simp only [hTE]
    exact prod_map_elim lab E _
  have hsplit : ∀ κ, (if P.residual R κ * P.addedProduct R T κ = D then P.classWeight R κ
      else 0) =
      (if (∃ j, labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) ≠ 0) ∧
          K₀ * ∏ j, E j = D then P.classWeight R κ else 0) +
        (if (∀ j, labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) = 0) ∧
          P.residual R κ = D then P.classWeight R κ else 0) := by
    intro κ
    by_cases hl : ∃ j, labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) ≠ 0
    · obtain ⟨hres, hone⟩ := hlab κ hl
      have hadd' : P.residual R κ * P.addedProduct R T κ = K₀ * ∏ j, E j := by
        rw [hadd, hres]
        simp only [hone, pow_one]
      have hn : ¬ ((∀ j, labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) = 0) ∧
          P.residual R κ = D) := fun h => hl.elim fun j hj => hj (h.1 j)
      rw [ite_eq_right hn, add_zero]
      by_cases hD : K₀ * ∏ j, E j = D
      · rw [ite_eq_left (hadd'.trans hD), ite_eq_left (And.intro hl hD)]
      · have hn₁ : ¬ (P.residual R κ * P.addedProduct R T κ = D) :=
          fun h => hD (hadd'.symm.trans h)
        have hn₂ : ¬ ((∃ j, labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) ≠ 0) ∧
          K₀ * ∏ j, E j = D) := fun h => hD h.2
        rw [ite_eq_right hn₁, ite_eq_right hn₂]
    · have h0 : ∀ j, labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) = 0 := by
        simpa only [not_exists, not_not] using hl
      have hadd' : P.residual R κ * P.addedProduct R T κ = P.residual R κ := by
        rw [hadd]
        simp only [h0, pow_zero, Finset.prod_const_one, mul_one]
      have hn : ¬ ((∃ j, labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) ≠ 0) ∧
          K₀ * ∏ j, E j = D) := fun h => hl h.1
      rw [ite_eq_right hn, zero_add]
      by_cases hD : P.residual R κ = D
      · rw [ite_eq_left (hadd'.trans hD), ite_eq_left (And.intro h0 hD)]
      · have hn₁ : ¬ (P.residual R κ * P.addedProduct R T κ = D) :=
          fun h => hD (hadd'.symm.trans h)
        have hn₂ : ¬ ((∀ j, labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) = 0) ∧
          P.residual R κ = D) := fun h => hD h.2
        rw [ite_eq_right hn₁, ite_eq_right hn₂]
  rw [tsum_subtype_ite, tsum_congr hsplit, tsum_add, ← tsum_subtype_ite, ← tsum_subtype_ite]
  congr 1
  · by_cases hD : K₀ * ∏ j, E j = D
    · rw [← hD, Series.single_apply_self, ← hsum]
      exact (Equiv.subtypeEquivRight (p := fun κ =>
        (∃ j, labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) ≠ 0) ∧
          K₀ * ∏ j, E j = K₀ * ∏ j, E j)
        (q := fun κ => ∃ j, labelCount lab j (Execution.rep P.clause (· ∈ R) .closed κ) ≠ 0)
        fun _ => and_iff_left rfl).tsum_eq fun κ => P.classWeight R κ.1
    · rw [Series.single_apply_of_ne 1 (Ne.symm hD)]
      exact tsum_eq_zero_iff.2 fun κ => absurd κ.2.2 hD
  · exact congrFun hrec D

end Formula

end Contraction.AtOne
