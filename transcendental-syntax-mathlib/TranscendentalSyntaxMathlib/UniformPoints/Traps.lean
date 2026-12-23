import Mathlib.Tactic.Abel
import TranscendentalSyntaxMathlib.ProofNets.Cycles
import TranscendentalSyntaxMathlib.UniformPoints.Formulas
import TranscendentalSyntaxMathlib.UniformPoints.Shifts

/-!
# Traps

Paper III (Logic) at main c907da17, the trap of the appendix proof of Lemma 5.83 (LOG-196), for any
shift system: the lemma U2 of the targets of Theorem 5.84 (LOG-194), read in one set of symbols over
any model of the rules of `Execution.lean`. Take cycle data of a linking of `F` that is not a mix
net (`CycleData` in `ProofNets/Cycles.lean`), a shift system and an interpretation by tight types.
A *trap* chooses a shiftable test `y_ℓ` of each leaf `ℓ` outside the cycle, a test `δ_i` on the
two leaves `ι_i` and `o_i` of each block of the cycle, and a tolerated scalar `t`. The test `x^H` of
a subformula `H` is the sum of the `δ_i` with `n_i` in `H` and of the `y_ℓ` with `ℓ` in `H`, with
the gain `κ` at each other tensor of `H` and `t` at each par.

* **Traps** (`Trap`, `Trap.test`, `Trap.test_tensor_of_splits`, `Trap.test_tensor_of_not_splits`):
  the data and the test `x^H`, by recursion on `H`. The node `n_i` is the tensor whose premises
  split `i`; there is at most one, by fact (ii) of `Cycles.lean`.
* **Hypothesis (TC)** (`Trap.MeetsSafePoints`): each `δ_i` meets every two safe points of `ι_i`
  and `o_i` in `K_L`.
* **Support** (`Trap.liesOn_test`): `x^H` lies on the leaves of `H`, with the signs of the tests,
  and has no literal at the end in `H` of a `δ_i` that straddles `H`.
* **Safe points from shiftable tests** (`liesOn_execute_add`, `safe_execute_add`): if `x + y` is
  a shiftable test of a tight type for every shiftable test `y` of its leaf `r`, and `x` has no
  literal at `r`, then executing every leaf but `r` in `u + x`, for a point `u`, gives a safe point
  of `r`.
* **The node `n_i`** (`shiftable_tensor_of_meetsSafePoints`): by staging, `x^{n_i}` meets a sum
  `u₁ + u₂` of points as `δ_i` meets the safe points `v` and `v'` that `u₁` and `u₂` give, so (TC)
  makes it shiftable.
* **Lemma U2** (`Trap.shiftable_test`), by induction on the subformula, with facts (i) to (iii) of
  `Cycles.lean`: (N) if no `δ_i` straddles `H`, `x^H` is a shiftable test of `H`; (O) if `δ_i`
  straddles `H` at its leaf `r`, `x^H + y` is a shiftable test of `H` for every shiftable test `y`
  of `r`. The steps at a par and at a tensor other than the `n_i` are Lemma U1
  (`Shiftable.par`, `Shiftable.tensor`).
* **The whole formula** (`Trap.shiftable_test_self`, `Trap.execute_mem_acceptedWith`): no `δ_i`
  straddles `F`, so `x^F` is a shiftable test of `F`, and it meets every point of `F` in `K_L`.

Core declarations used: `Sign`. Package declarations used: `Formula`, `Formula.leaves`,
`Formula.DistinctLeaves`, `Formula.Subterm`, `Formula.Subterm.refl`,
`Formula.Subterm.leaves_subset`, `Formula.Subterm.distinctLeaves`, `Formula.Subterm.tensor_left`,
`Formula.Subterm.tensor_right`, `Formula.Subterm.par_left`, `Formula.Subterm.par_right`,
`CycleData`, `CycleData.IsCycleLeaf`, `CycleData.Straddles`, `CycleData.Splits`,
`CycleData.straddles_singleton`, `CycleData.not_straddles_leaves`, `CycleData.eq_of_straddles`,
`CycleData.not_splits_par`, `CycleData.not_straddles_of_splits`, `CycleData.eq_of_splits`,
`CycleData.straddles_left_of_splits`, `CycleData.straddles_right_of_splits`,
`CycleData.straddles_union_left`, `CycleData.straddles_union_right`,
`CycleData.straddles_of_subset`, `CycleData.splits_of_straddles` (from `ProofNets/`); and the
declarations of `Execution.lean`, `Polars.lean`, `Formulas.lean` and `Shifts.lean`.
-/

namespace Contraction.UniformPoints

open TranscendentalSyntax (Sign)
open TranscendentalSyntax.ProofNets
open OneSetExecution

universe u v

variable {Sym : Type u} {Ser : Type v} [AddCommMonoid Ser] [OneSetExecution Sym Ser]
  {q : Ser → Prop} {s : Sym → Sign}

/-! ## Safe points from shiftable tests -/

/-- **Executing part of an interface**: if `u` lies on `R` with the signs `t` and `x` on `A`, then
`(u + x)_A` lies on `R \ A` with the signs `t`. -/
theorem liesOn_execute_add {u x : Ser} {t t' : Sym → Sign} {R A : Set Sym} (hu : LiesOn u t R) (hx : LiesOn x t' A) :
    LiesOn (execute A (u + x)) t (R \ A) := by
  intro a e ha
  obtain ⟨haA, ha⟩ := hasLiteral_execute ha
  rcases hasLiteral_add ha with ha | ha
  · exact ⟨⟨(hu a e ha).1, haA⟩, (hu a e ha).2⟩
  · exact absurd (hx a e ha).1 haA

variable (S : ShiftSystem q)

/-- **Safe points from shiftable tests** (the step at the node `n_i` of the proof of Lemma U2): if
`x` lies on `R` but its leaf `r`, and `x + y` is a shiftable test of a tight type on `R` for every
shiftable test `y` of `r`, then `(u + x)_{R \ {r}}` is a safe point of `r` for every point `u`: a
shiftable `y` meets it in `(u + (x + y))_R`, by staging. -/
theorem safe_execute_add {R : Set Sym} {P X : Set Ser} (hRX : IsTight q s R P X) {r : Sym}
    (hr : r ∈ R) {Xr : Set Ser} {x : Ser} (hx : LiesOn x (flipSigns s) (R \ {r}))
    (h : ∀ y, Shiftable S s {r} Xr y → Shiftable S s R X (x + y)) {u : Ser} (hu : u ∈ P) :
    Safe S s {r} Xr (execute (R \ {r}) (u + x)) := by
  have hRr : R \ (R \ {r}) = {r} := Set.sdiff_sdiff_cancel_left (Set.singleton_subset_iff.2 hr)
  have hv := liesOn_execute_add (hRX.liesOn_points u hu) hx
  rw [hRr] at hv
  refine ⟨hv, fun y hy => ?_⟩
  have hyR : NoLiteralOn y (R \ {r}) := hy.1.noLiteralOn Set.disjoint_sdiff_right
  rw [execute_add_execute (R \ {r}) {r} _ y hyR, Set.sdiff_union_self,
    Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.2 hr), add_assoc]
  exact (h y hy).meet S hRX hu

variable [DecidableEq Sym]

/-- **The node `n_i`** (the last step of the proof of Lemma U2): for a tensor `A ⊗ B` with leaves
`r₁` of `A` and `r₂` of `B`, a test `x₁` on the leaves of `A` but `r₁` such that `x₁ + y` is a
shiftable test of `A` for every shiftable test `y` of `r₁`, a test `x₂` likewise for `B` and
`r₂`, and a test `d` on `{r₁, r₂}` that meets every two safe points of `r₁` and `r₂` in `K_L`, the
test `x₁ + x₂ + d` of `A ⊗ B` is shiftable. By staging, it meets a sum `u₁ + u₂` of points as `d`
meets the safe points `(u₁ + x₁)_{A \ r₁}` and `(u₂ + x₂)_{B \ r₂}`. -/
theorem shiftable_tensor_of_meetsSafePoints (T : Interpretation q s) {A B : Formula Sym}
    (hAB : Disjoint A.leaves B.leaves) {r₁ r₂ : Sym} (hr₁ : r₁ ∈ A.leaves) (hr₂ : r₂ ∈ B.leaves)
    {x₁ x₂ d : Ser} (hx₁ : LiesOn x₁ (flipSigns s) (↑A.leaves \ {r₁}))
    (hx₂ : LiesOn x₂ (flipSigns s) (↑B.leaves \ {r₂})) (hd : LiesOn d (flipSigns s) {r₁, r₂})
    (h₁ : ∀ y, Shiftable S s {r₁} (T.leafTests r₁) y →
      Shiftable S s ↑A.leaves (T.tests A) (x₁ + y))
    (h₂ : ∀ y, Shiftable S s {r₂} (T.leafTests r₂) y →
      Shiftable S s ↑B.leaves (T.tests B) (x₂ + y))
    (hd' : ∀ v v', Safe S s {r₁} (T.leafTests r₁) v → Safe S s {r₂} (T.leafTests r₂) v' →
      execute {r₁, r₂} (v + v' + d) ∈ acceptedWith q S.tolerated) :
    Shiftable S s ↑(A.leaves ∪ B.leaves) (T.tests (.tensor A B)) (x₁ + x₂ + d) := by
  have hAB' : Disjoint (↑A.leaves : Set Sym) ↑B.leaves := Finset.disjoint_coe.2 hAB
  have hr₁B : r₁ ∉ B.leaves := Finset.disjoint_left.1 hAB hr₁
  have hr₂A : r₂ ∉ A.leaves := Finset.disjoint_right.1 hAB hr₂
  rw [T.tests_tensor, Finset.coe_union]
  refine (shiftable_iff_of_eq_polarOn S rfl
    (liesOn_of_mem_add (fun u hu => T.liesOn_of_mem_points hu)
      (fun u hu => T.liesOn_of_mem_points hu))).2 ⟨?_, ?_⟩
  · refine ((hx₁.mono (Set.sdiff_subset.trans Set.subset_union_left)).add
      (hx₂.mono (Set.sdiff_subset.trans Set.subset_union_right))).add (hd.mono ?_)
    rintro a (rfl | rfl)
    · exact Or.inl hr₁
    · exact Or.inr hr₂
  rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  have h := hd' _ _ (safe_execute_add S (T.isTight A) hr₁ hx₁ h₁ hu₁)
    (safe_execute_add S (T.isTight B) hr₂ hx₂ h₂ hu₂)
  have hu₁' : LiesOn u₁ s ↑A.leaves := T.liesOn_of_mem_points hu₁
  have hu₂' : LiesOn u₂ s ↑B.leaves := T.liesOn_of_mem_points hu₂
  have hA'B' : Disjoint (↑A.leaves \ {r₁} : Set Sym) (↑B.leaves \ {r₂}) :=
    hAB'.mono Set.sdiff_subset Set.sdiff_subset
  have hσ₁ : NoLiteralOn (u₁ + x₁) (↑B.leaves \ {r₂}) :=
    (hu₁'.noLiteralOn (hAB'.mono_right Set.sdiff_subset)).add (hx₁.noLiteralOn hA'B')
  have hσ₂ : NoLiteralOn (u₂ + x₂) (↑A.leaves \ {r₁}) :=
    (hu₂'.noLiteralOn (hAB'.symm.mono_right Set.sdiff_subset)).add (hx₂.noLiteralOn hA'B'.symm)
  rw [← execute_union _ _ _ _ hA'B' hσ₁ hσ₂] at h
  have hdA'B' : NoLiteralOn d ((↑A.leaves \ {r₁}) ∪ (↑B.leaves \ {r₂})) := by
    refine hd.noLiteralOn (Set.disjoint_left.2 ?_)
    rintro a (rfl | rfl) (⟨ha, ha'⟩ | ⟨ha, ha'⟩)
    · exact ha' rfl
    · exact hr₁B ha
    · exact hr₂A ha
    · exact ha' rfl
  rw [execute_add_execute _ {r₁, r₂} _ d hdA'B'] at h
  have hset : (↑A.leaves \ {r₁}) ∪ (↑B.leaves \ {r₂}) ∪ {r₁, r₂} =
      (↑A.leaves ∪ ↑B.leaves : Set Sym) := by
    ext a
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_coe]
    constructor
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | rfl | rfl)
      exacts [Or.inl h, Or.inr h, Or.inl hr₁, Or.inr hr₂]
    · rintro (h | h)
      · by_cases ha : a = r₁
        · exact Or.inr (Or.inl ha)
        · exact Or.inl (Or.inl ⟨h, ha⟩)
      · by_cases ha : a = r₂
        · exact Or.inr (Or.inr ha)
        · exact Or.inl (Or.inr ⟨h, ha⟩)
  rw [hset, show u₁ + x₁ + (u₂ + x₂) + d = u₁ + u₂ + (x₁ + x₂ + d) by abel] at h
  exact h

/-! ## Traps -/

variable {F : Formula Sym} {L : Finset (Sym × Sym)}

/-- **A trap** (the data of Lemma U2 of the targets of Theorem 5.84 (LOG-194); the test of the
appendix proof of Lemma 5.83 (LOG-196)) for cycle data `D` of a linking of `F`, a shift system `S`
and an interpretation `T`: a shiftable test `y_ℓ` of each leaf `ℓ` of `F` outside the cycle, a test
`δ_i` on the leaves `ι_i` and `o_i` of each block of the cycle, and a tolerated scalar `t`. -/
structure Trap (T : Interpretation q s) (D : CycleData F L) where
  /-- The tests `y_ℓ` of the leaves outside the cycle. -/
  leafTest : Sym → Ser
  /-- The tests `δ_i` on `ι_i` and `o_i`. -/
  blockTest : Fin D.length → Ser
  /-- The tolerated scalar `t` at the pars. -/
  shift : Ser
  shiftable_leafTest : ∀ a ∈ F.leaves, ¬D.IsCycleLeaf a →
    Shiftable S s {a} (T.leafTests a) (leafTest a)
  liesOn_blockTest : ∀ i, LiesOn (blockTest i) (flipSigns s) {D.inLeaf i, D.outLeaf i}
  shift_mem : shift ∈ S.tolerated

namespace Trap

variable {S} {T : Interpretation q s} {D : CycleData F L} (θ : Trap S T D)

open scoped Classical in
/-- **The trap test `x^H`** of a formula `H`: at a leaf of the cycle the unit `0`, at another leaf
`ℓ` the test `y_ℓ`; at a par the sum of the tests of the premises and `t`; at a tensor the sum of
the tests of the premises and `δ_i` if the premises split `i`, the gain `κ` if they split none. -/
noncomputable def test : Formula Sym → Ser
  | .leaf a => if D.IsCycleLeaf a then 0 else θ.leafTest a
  | .tensor A B => test A + test B +
      if h : ∃ i, D.Splits A.leaves B.leaves i then θ.blockTest h.choose else S.gain
  | .par A B => test A + test B + θ.shift

open scoped Classical in
theorem test_leaf (a : Sym) :
    θ.test (.leaf a) = if D.IsCycleLeaf a then 0 else θ.leafTest a := rfl

theorem test_par (A B : Formula Sym) : θ.test (.par A B) = θ.test A + θ.test B + θ.shift := rfl

/-- At the node `n_i`, whose premises split `i`, the trap test adds `δ_i`. -/
theorem test_tensor_of_splits (hF : F.DistinctLeaves) {A B : Formula Sym}
    (hH : (Formula.tensor A B).Subterm F) {i : Fin D.length} (hi : D.Splits A.leaves B.leaves i) :
    θ.test (.tensor A B) = θ.test A + θ.test B + θ.blockTest i := by
  classical
  have h : ∃ i, D.Splits A.leaves B.leaves i := ⟨i, hi⟩
  rw [test, dite_eq_left h, CycleData.eq_of_splits hF hH h.choose_spec hi]

/-- At a tensor whose premises split no `i`, the trap test adds the gain `κ`. -/
theorem test_tensor_of_not_splits {A B : Formula Sym}
    (hs : ¬∃ i, D.Splits A.leaves B.leaves i) :
    θ.test (.tensor A B) = θ.test A + θ.test B + S.gain := by
  classical
  rw [test, dite_eq_right hs]

/-- **Hypothesis (TC)** of Lemma U2 (the targets of Theorem 5.84 (LOG-194)): each `δ_i` meets every
two safe points `v` of `ι_i` and `v'` of `o_i` in `K_L`, `(v + v' + δ_i)_{ι_i, o_i} ∈ K_L`. -/
def MeetsSafePoints : Prop :=
  ∀ i v v', Safe S s {D.inLeaf i} (T.leafTests (D.inLeaf i)) v →
    Safe S s {D.outLeaf i} (T.leafTests (D.outLeaf i)) v' →
    execute {D.inLeaf i, D.outLeaf i} (v + v' + θ.blockTest i) ∈ acceptedWith q S.tolerated

/-- At a node that splits no `i`, with `δ_i` straddling it at `r`: the sum of the tests of the
premises and a scalar has no literal at `r` if the test of the premise that holds `r` has none. -/
private theorem noLiteralOn_node {A B : Formula Sym} (hAB : Disjoint A.leaves B.leaves)
    {xA xB c : Ser} (hc : IsScalar c) (hAl : LiesOn xA (flipSigns s) ↑A.leaves)
    (hBl : LiesOn xB (flipSigns s) ↑B.leaves)
    (hAr : ∀ i r, D.Straddles A.leaves i → r ∈ A.leaves → (r = D.inLeaf i ∨ r = D.outLeaf i) →
      NoLiteralOn xA {r})
    (hBr : ∀ i r, D.Straddles B.leaves i → r ∈ B.leaves → (r = D.inLeaf i ∨ r = D.outLeaf i) →
      NoLiteralOn xB {r})
    {i : Fin D.length} {r : Sym} (hi : D.Straddles (A.leaves ∪ B.leaves) i)
    (hr : r ∈ A.leaves ∪ B.leaves) (hre : r = D.inLeaf i ∨ r = D.outLeaf i) :
    NoLiteralOn (xA + xB + c) {r} := by
  refine NoLiteralOn.add ?_ (hc.noLiteralOn _)
  rcases Finset.mem_union.1 hr with hrA | hrB
  · refine (hAr i r (CycleData.straddles_of_subset Finset.subset_union_left hi hrA hre) hrA
      hre).add (hBl.noLiteralOn (Set.disjoint_singleton_right.2 ?_))
    exact fun h => Finset.disjoint_left.1 hAB hrA h
  · refine NoLiteralOn.add (hAl.noLiteralOn (Set.disjoint_singleton_right.2 ?_))
      (hBr i r (CycleData.straddles_of_subset Finset.subset_union_right hi hrB hre) hrB hre)
    exact fun h => Finset.disjoint_right.1 hAB hrB h

/-- **Support of the trap test**: `x^H` lies on the leaves of `H`, with the signs of the tests,
and has no literal at the end `r` in `H` of a `δ_i` that straddles `H`. -/
theorem liesOn_test (hF : F.DistinctLeaves) {H : Formula Sym} (hH : H.Subterm F) :
    LiesOn (θ.test H) (flipSigns s) ↑H.leaves ∧
      ∀ i r, D.Straddles H.leaves i → r ∈ H.leaves → (r = D.inLeaf i ∨ r = D.outLeaf i) →
        NoLiteralOn (θ.test H) {r} := by
  classical
  induction H with
  | leaf a =>
    by_cases hc : D.IsCycleLeaf a
    · rw [test_leaf, ite_eq_left hc]
      exact ⟨liesOn_zero _ _, fun _ _ _ _ _ => noLiteralOn_zero _⟩
    · rw [test_leaf, ite_eq_right hc]
      refine ⟨?_, fun i r _ hr hre => ?_⟩
      · have h := (θ.shiftable_leafTest a (hH.leaves_subset (Finset.mem_singleton_self a)) hc).1
        simpa [Formula.leaves] using h
      · have hra : r = a := Finset.mem_singleton.1 hr
        exact absurd ⟨i, hre.imp (fun h => h.symm.trans hra) (fun h => h.symm.trans hra)⟩ hc
  | tensor A B ihA ihB =>
    obtain ⟨hAl, hAr⟩ := ihA hH.tensor_left
    obtain ⟨hBl, hBr⟩ := ihB hH.tensor_right
    have hAB : Disjoint A.leaves B.leaves := (hH.distinctLeaves hF).2.2
    have hl : ∀ {c : Ser}, LiesOn c (flipSigns s) ↑(A.leaves ∪ B.leaves) →
        LiesOn (θ.test A + θ.test B + c) (flipSigns s) ↑(Formula.tensor A B).leaves := by
      intro c hc
      have h := ((hAl.mono Set.subset_union_left).add (hBl.mono Set.subset_union_right)).add
        (hc.mono (Finset.coe_union A.leaves B.leaves).subset)
      rwa [← Finset.coe_union] at h
    by_cases hs : ∃ i, D.Splits A.leaves B.leaves i
    · obtain ⟨i₀, hi₀⟩ := hs
      rw [θ.test_tensor_of_splits hF hH hi₀]
      refine ⟨hl ((θ.liesOn_blockTest i₀).mono ?_),
        fun i r hi _ _ => absurd hi (CycleData.not_straddles_of_splits hF hH hi₀)⟩
      rintro a (rfl | rfl) <;> rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Finset.mem_coe.2 (Finset.mem_union_left _ h1)
      · exact Finset.mem_coe.2 (Finset.mem_union_right _ h2)
      · exact Finset.mem_coe.2 (Finset.mem_union_right _ h2)
      · exact Finset.mem_coe.2 (Finset.mem_union_left _ h1)
    · rw [θ.test_tensor_of_not_splits hs]
      exact ⟨hl (S.isScalar_gain.liesOn _ _), fun i r hi hr hre =>
        noLiteralOn_node hAB S.isScalar_gain hAl hBl hAr hBr hi hr hre⟩
  | par A B ihA ihB =>
    obtain ⟨hAl, hAr⟩ := ihA hH.par_left
    obtain ⟨hBl, hBr⟩ := ihB hH.par_right
    have hAB : Disjoint A.leaves B.leaves := (hH.distinctLeaves hF).2.2
    have ht : IsScalar θ.shift := S.isScalar_tolerated _ θ.shift_mem
    rw [test_par]
    refine ⟨?_, fun i r hi hr hre => noLiteralOn_node hAB ht hAl hBl hAr hBr hi hr hre⟩
    have h := ((hAl.mono Set.subset_union_left).add (hBl.mono Set.subset_union_right)).add
      (ht.liesOn (flipSigns s) (↑A.leaves ∪ ↑B.leaves))
    rwa [← Finset.coe_union] at h

/-- At a par, or at a tensor that splits no `i`, Lemma U1 combines the shiftable tests of the
premises, with the scalar `c` at the node: case (N) when no `δ_j` straddles either premise, and
case (O) when `δ_i` straddles the node at its leaf `r`. -/
private theorem shiftable_node {A B : Formula Sym} (hAB : Disjoint A.leaves B.leaves)
    (hH : ∃ G : Formula Sym, G.Subterm F ∧ G.leaves = A.leaves ∪ B.leaves) (hF : F.DistinctLeaves)
    (hns : ∀ j, ¬D.Splits A.leaves B.leaves j) {X : Set Ser} {c : Ser}
    (key : ∀ {x y}, Shiftable S s ↑A.leaves (T.tests A) x →
      Shiftable S s ↑B.leaves (T.tests B) y → Shiftable S s ↑(A.leaves ∪ B.leaves) X (x + y + c))
    (hAN : (∀ j, ¬D.Straddles A.leaves j) → Shiftable S s ↑A.leaves (T.tests A) (θ.test A))
    (hBN : (∀ j, ¬D.Straddles B.leaves j) → Shiftable S s ↑B.leaves (T.tests B) (θ.test B))
    (hAO : ∀ i r, D.Straddles A.leaves i → r ∈ A.leaves → (r = D.inLeaf i ∨ r = D.outLeaf i) →
      ∀ y, Shiftable S s {r} (T.leafTests r) y →
        Shiftable S s ↑A.leaves (T.tests A) (θ.test A + y))
    (hBO : ∀ i r, D.Straddles B.leaves i → r ∈ B.leaves → (r = D.inLeaf i ∨ r = D.outLeaf i) →
      ∀ y, Shiftable S s {r} (T.leafTests r) y →
        Shiftable S s ↑B.leaves (T.tests B) (θ.test B + y)) :
    ((∀ j, ¬D.Straddles (A.leaves ∪ B.leaves) j) →
        Shiftable S s ↑(A.leaves ∪ B.leaves) X (θ.test A + θ.test B + c)) ∧
      ∀ i r, D.Straddles (A.leaves ∪ B.leaves) i → r ∈ A.leaves ∪ B.leaves →
        (r = D.inLeaf i ∨ r = D.outLeaf i) → ∀ y, Shiftable S s {r} (T.leafTests r) y →
          Shiftable S s ↑(A.leaves ∪ B.leaves) X (θ.test A + θ.test B + c + y) := by
  obtain ⟨G, hG, hGl⟩ := hH
  -- a `δ_j` that straddles a premise straddles the node, by fact (iii)
  have hupA : ∀ j, D.Straddles A.leaves j → D.Straddles (A.leaves ∪ B.leaves) j :=
    fun j hj => CycleData.straddles_union_left hj (hns j)
  have hupB : ∀ j, D.Straddles B.leaves j → D.Straddles (A.leaves ∪ B.leaves) j :=
    fun j hj => CycleData.straddles_union_right hj (hns j)
  -- at most one `δ` straddles the node, by fact (i)
  have huniq : ∀ i j, D.Straddles (A.leaves ∪ B.leaves) i →
      D.Straddles (A.leaves ∪ B.leaves) j → i = j := by
    intro i j hi hj
    rw [← hGl] at hi hj
    exact CycleData.eq_of_straddles hF hG hi hj
  refine ⟨fun hN => key (hAN fun j hj => hN j (hupA j hj)) (hBN fun j hj => hN j (hupB j hj)),
    fun i r hi hr hre y hy => ?_⟩
  rcases Finset.mem_union.1 hr with hrA | hrB
  · have hiA := CycleData.straddles_of_subset Finset.subset_union_left hi hrA hre
    have hBN' : ∀ j, ¬D.Straddles B.leaves j := fun j hj => by
      obtain rfl := huniq j i (hupB j hj) hi
      exact hns j (CycleData.splits_of_straddles hAB hiA hj)
    have h := key (hAO i r hiA hrA hre y hy) (hBN hBN')
    rwa [show θ.test A + y + θ.test B + c = θ.test A + θ.test B + c + y by abel] at h
  · have hiB := CycleData.straddles_of_subset Finset.subset_union_right hi hrB hre
    have hAN' : ∀ j, ¬D.Straddles A.leaves j := fun j hj => by
      obtain rfl := huniq j i (hupA j hj) hi
      exact hns j (CycleData.splits_of_straddles hAB hj hiB)
    have h := key (hAN hAN') (hBO i r hiB hrB hre y hy)
    rwa [show θ.test A + (θ.test B + y) + c = θ.test A + θ.test B + c + y by abel] at h

/-- **Lemma U2 (traps)** (the targets of Theorem 5.84 (LOG-194); the trap of the appendix proof of
Lemma 5.83 (LOG-196), for any shift system): under (TC), for a subformula `H` of a formula with
distinct leaves, (N) if no `δ_i` straddles `H`, `x^H` is a shiftable test of `H`; (O) if `δ_i`
straddles `H` at its leaf `r`, `x^H + y` is a shiftable test of `H` for every shiftable test `y` of
`r`. By induction on `H`, with facts (i) to (iii) and Lemma U1. -/
theorem shiftable_test (hθ : θ.MeetsSafePoints) (hF : F.DistinctLeaves) {H : Formula Sym}
    (hH : H.Subterm F) :
    ((∀ j, ¬D.Straddles H.leaves j) → Shiftable S s ↑H.leaves (T.tests H) (θ.test H)) ∧
      ∀ i r, D.Straddles H.leaves i → r ∈ H.leaves → (r = D.inLeaf i ∨ r = D.outLeaf i) →
        ∀ y, Shiftable S s {r} (T.leafTests r) y →
          Shiftable S s ↑H.leaves (T.tests H) (θ.test H + y) := by
  classical
  induction H with
  | leaf a =>
    have hleaves : (↑(Formula.leaf a).leaves : Set Sym) = {a} := by simp [Formula.leaves]
    rw [hleaves, T.tests_leaf]
    refine ⟨fun hN => ?_, fun i r _ hr hre y hy => ?_⟩
    · have hc : ¬D.IsCycleLeaf a := by
        rintro ⟨i, h | h⟩
        · exact hN i (CycleData.straddles_singleton hF (Or.inl h.symm))
        · exact hN i (CycleData.straddles_singleton hF (Or.inr h.symm))
      rw [test_leaf, ite_eq_right hc]
      exact θ.shiftable_leafTest a (hH.leaves_subset (Finset.mem_singleton_self a)) hc
    · have hra : r = a := Finset.mem_singleton.1 hr
      rw [hra] at hre hy
      have hc : D.IsCycleLeaf a := ⟨i, hre.imp Eq.symm Eq.symm⟩
      rw [test_leaf, ite_eq_left hc, zero_add]
      exact hy
  | tensor A B ihA ihB =>
    have hA := hH.tensor_left
    have hB := hH.tensor_right
    have hAB : Disjoint A.leaves B.leaves := (hH.distinctLeaves hF).2.2
    obtain ⟨hAN, hAO⟩ := ihA hA
    obtain ⟨hBN, hBO⟩ := ihB hB
    by_cases hs : ∃ i, D.Splits A.leaves B.leaves i
    · -- the node `n_{i₀}`
      obtain ⟨i₀, hi₀⟩ := hs
      refine ⟨fun _ => ?_,
        fun i r hi _ _ _ _ => absurd hi (CycleData.not_straddles_of_splits hF hH hi₀)⟩
      rw [θ.test_tensor_of_splits hF hH hi₀]
      obtain ⟨hAl, hAr⟩ := θ.liesOn_test hF hA
      obtain ⟨hBl, hBr⟩ := θ.liesOn_test hF hB
      have hA0 := CycleData.straddles_left_of_splits hAB hi₀
      have hB0 := CycleData.straddles_right_of_splits hAB hi₀
      rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact shiftable_tensor_of_meetsSafePoints S T hAB h1 h2
          (hAl.diff (hAr i₀ _ hA0 h1 (Or.inl rfl))) (hBl.diff (hBr i₀ _ hB0 h2 (Or.inr rfl)))
          (θ.liesOn_blockTest i₀) (hAO i₀ _ hA0 h1 (Or.inl rfl))
          (hBO i₀ _ hB0 h2 (Or.inr rfl)) (hθ i₀)
      · refine shiftable_tensor_of_meetsSafePoints S T hAB h1 h2
          (hAl.diff (hAr i₀ _ hA0 h1 (Or.inr rfl))) (hBl.diff (hBr i₀ _ hB0 h2 (Or.inl rfl)))
          (by rw [Set.pair_comm]; exact θ.liesOn_blockTest i₀) (hAO i₀ _ hA0 h1 (Or.inr rfl))
          (hBO i₀ _ hB0 h2 (Or.inl rfl)) (fun v v' hv hv' => ?_)
        rw [Set.pair_comm, add_comm v v']
        exact hθ i₀ v' v hv' hv
    · rw [θ.test_tensor_of_not_splits hs]
      refine shiftable_node θ hAB ⟨_, hH, rfl⟩ hF (fun j hj => hs ⟨j, hj⟩) ?_ hAN hBN hAO hBO
      intro x y hx hy
      have h := Shiftable.tensor S (Finset.disjoint_coe.2 hAB) (T.isTight A) (T.isTight B) hx hy
      rw [← Finset.coe_union] at h
      exact h
  | par A B ihA ihB =>
    have hAB : Disjoint A.leaves B.leaves := (hH.distinctLeaves hF).2.2
    obtain ⟨hAN, hAO⟩ := ihA hH.par_left
    obtain ⟨hBN, hBO⟩ := ihB hH.par_right
    rw [test_par]
    refine shiftable_node θ hAB ⟨_, hH, rfl⟩ hF (fun j => CycleData.not_splits_par hF hH j) ?_
      hAN hBN hAO hBO
    intro x y hx hy
    have h := Shiftable.par S (T.isTight A) (T.isTight B) hx hy θ.shift_mem
    rw [← Finset.coe_union] at h
    exact h

/-- **The trap test of the whole formula is shiftable** (case (N) of Lemma U2 at `F`): no `δ_i`
straddles `F`, as both ends of each lie in `F`. -/
theorem shiftable_test_self (hθ : θ.MeetsSafePoints) (hF : F.DistinctLeaves) :
    Shiftable S s ↑F.leaves (T.tests F) (θ.test F) :=
  (θ.shiftable_test hθ hF .refl).1 fun j => CycleData.not_straddles_leaves hF j

/-- **The trap test meets every point of `F` in `K_L`.** -/
theorem execute_mem_acceptedWith (hθ : θ.MeetsSafePoints) (hF : F.DistinctLeaves) {u : Ser}
    (hu : u ∈ T.points F) : execute ↑F.leaves (u + θ.test F) ∈ acceptedWith q S.tolerated :=
  (θ.shiftable_test_self hθ hF).meet S (T.isTight F) hu

end Trap

end Contraction.UniformPoints
