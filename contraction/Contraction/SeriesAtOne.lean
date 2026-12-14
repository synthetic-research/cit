import Contraction.Configuration
import Mathlib.GroupTheory.GroupAction.Quotient
import TranscendentalSyntax.Execution.Reindexing
import Contraction.WeightedHiding.Weights

/-!
# Series at one

The coefficient space and canonical execution of Part III, using the
existing permutation-and-renaming configuration quotient and native
closed execution. Arbitrary source sets and extended nonnegative
weights are allowed. Presentation invariance, identity and staging
are separate theorems, not assumptions of these definitions.
-/

namespace Contraction

open TranscendentalSyntax
open scoped ENNReal BigOperators

universe u v

/-- All series at one, without a support or finiteness restriction. -/
abbrev SeriesAtOne (Symbol : Type v) := Configuration Symbol → ℝ≥0∞

namespace SeriesAtOne

/-- Aggregate an indexed presentation at the exact configuration quotient. -/
noncomputable def present {ι : Type u} {Symbol : Type v}
    (P : ι → Clause Symbol) (w : ι → ℝ≥0∞) : SeriesAtOne Symbol :=
  fun C => ∑' i : {i : ι // Configuration.mk (P i) = C}, w i.1

/-- Choose a list representative of each configuration once. -/
noncomputable def representative {Symbol : Type v}
    (C : Configuration Symbol) : Clause Symbol :=
  Classical.choose (Configuration.mk_surjective C)

theorem mk_representative {Symbol : Type v} (C : Configuration Symbol) :
    Configuration.mk (representative C) = C :=
  Classical.choose_spec (Configuration.mk_surjective C)

/-- Indexed execution with native full closure, evaluated at one.
The residual is read in the paper's actual configuration quotient,
rather than the core's mutual-instance relation. -/
noncomputable def executeIndexed {ι : Type u} {Symbol : Type v}
    [DecidableEq Symbol] (P : ι → Clause Symbol) (w : ι → ℝ≥0∞)
    (A : Symbol → Prop) : SeriesAtOne Symbol :=
  fun C => ∑' κ : {κ : Execution P A .closed //
      Configuration.mk (Execution.resolvent P A .closed κ) = C},
    groupoidWeight w (Execution.rep P A .closed κ.1)

/-- Canonical execution uses one index per configuration. Zero-weight
indices are permitted, but contribute zero to every class using them. -/
noncomputable def execute {Symbol : Type v} [DecidableEq Symbol]
    (S : SeriesAtOne Symbol) (A : Symbol → Prop) : SeriesAtOne Symbol :=
  executeIndexed representative S A

private theorem product_mono {ι : Type u} (w z : ι → ℝ≥0∞)
    (h : ∀ i, w i ≤ z i) (L : List ι) :
    (L.map w).prod ≤ (L.map z).prod := by
  induction L with
  | nil => exact le_rfl
  | cons i L ih =>
    simpa only [List.map_cons, List.prod_cons] using mul_le_mul' (h i) ih

/-- Indexed execution is monotone in all source weights. -/
theorem executeIndexed_mono {ι : Type u} {Symbol : Type v}
    [DecidableEq Symbol] (P : ι → Clause Symbol) (A : Symbol → Prop)
    {w z : ι → ℝ≥0∞} (h : ∀ i, w i ≤ z i) :
    executeIndexed P w A ≤ executeIndexed P z A := by
  intro C
  unfold executeIndexed
  apply ENNReal.tsum_le_tsum
  intro κ
  unfold groupoidWeight interactionWeight
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' (product_mono w z h _) le_rfl

/-- Canonical at-one execution is monotone. -/
theorem execute_mono {Symbol : Type v} [DecidableEq Symbol]
    (A : Symbol → Prop) {S T : SeriesAtOne Symbol} (h : S ≤ T) :
    execute S A ≤ execute T A :=
  executeIndexed_mono representative A h

/-- Finite independent choices factor over arbitrary index sets.
The weights can be zero or infinity. The choice space is not required
to be finite, and no restriction on the number of nonzero weights is
made. Fibre restrictions may be encoded by zero weights. -/
theorem tsum_fin_product {ι : Type u} (n : ℕ) (w : Fin n → ι → ℝ≥0∞) :
    (∑' f : Fin n → ι, ∏ j, w j (f j)) =
      ∏ j, ∑' i, w j i := by
  classical
  induction n with
  | zero =>
    let e : (Fin 0 → ι) ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ j => Fin.elim0 j
        left_inv := fun f => funext fun j => Fin.elim0 j
        right_inv := fun p => by cases p; rfl }
    calc
      _ = ∑' p : Unit, ∏ j : Fin 0, w j (e.symm p j) :=
        (e.symm.tsum_eq (fun f : Fin 0 → ι => ∏ j, w j (f j))).symm
      _ = _ := by simp
  | succ n ih =>
    let e : (Fin (n + 1) → ι) ≃ (Σ _ : ι, Fin n → ι) :=
      { toFun := fun f => ⟨f 0, fun j => f j.succ⟩
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by
          funext j
          refine Fin.cases ?_ (fun k => ?_) j
          · rfl
          · rfl
        right_inv := fun p => by
          rcases p with ⟨i, f⟩
          rfl }
    calc
      (∑' f : Fin (n + 1) → ι, ∏ j, w j (f j)) =
          ∑' p : (Σ _ : ι, Fin n → ι),
            ∏ j : Fin (n + 1), w j (e.symm p j) :=
        (e.symm.tsum_eq (fun f : Fin (n + 1) → ι => ∏ j, w j (f j))).symm
      _ = _ := by
        rw [ENNReal.tsum_sigma']
        calc
          _ = ∑' i : ι, w 0 i * (∏ j : Fin n, ∑' k, w j.succ k) := by
            refine tsum_congr fun i => ?_
            have h : ∀ f : Fin n → ι,
                (∏ j : Fin (n + 1), w j (Fin.cons (α := fun _ => ι) i f j)) =
                  w 0 i * (∏ j : Fin n, w j.succ (f j)) := by
              intro f
              exact Fin.prod_univ_succ (fun j => w j (Fin.cons (α := fun _ => ι) i f j))
            change (∑' b : Fin n → ι, ∏ j : Fin (n + 1),
              w j (Fin.cons (α := fun _ => ι) i b j)) = _
            rw [tsum_congr h, ENNReal.tsum_mul_left,
              ih (fun j k => w j.succ k)]
          _ = _ := by rw [ENNReal.tsum_mul_right, Fin.prod_univ_succ]



/-- Finite independent choices with a potentially different, arbitrary
choice type at every position. In particular, an empty fibre is allowed. -/
theorem tsum_fin_dependent_product (n : ℕ) (I : Fin n → Type u)
    (w : (j : Fin n) → I j → ℝ≥0∞) :
    (∑' x : (j : Fin n) → I j, ∏ j, w j (x j)) =
      ∏ j, ∑' i : I j, w j i := by
  classical
  induction n with
  | zero =>
    let e : ((j : Fin 0) → I j) ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ j => Fin.elim0 j
        left_inv := fun x => funext fun j => Fin.elim0 j
        right_inv := fun p => by cases p; rfl }
    calc
      _ = ∑' p : Unit, ∏ j : Fin 0, w j (e.symm p j) :=
        (e.symm.tsum_eq (fun x : (j : Fin 0) → I j => ∏ j, w j (x j))).symm
      _ = _ := by simp
  | succ n ih =>
    let e : ((j : Fin (n + 1)) → I j) ≃
        (Σ _ : I 0, (j : Fin n) → I j.succ) :=
      { toFun := fun x => ⟨x 0, fun j => x j.succ⟩
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by
          funext j
          refine Fin.cases ?_ (fun k => ?_) j
          · rfl
          · rfl
        right_inv := fun p => by
          rcases p with ⟨i, x⟩
          rfl }
    calc
      (∑' x : (j : Fin (n + 1)) → I j, ∏ j, w j (x j)) =
          ∑' p : (Σ _ : I 0, (j : Fin n) → I j.succ),
            ∏ j : Fin (n + 1), w j (e.symm p j) :=
        (e.symm.tsum_eq (fun x : (j : Fin (n + 1)) → I j => ∏ j, w j (x j))).symm
      _ = _ := by
        rw [ENNReal.tsum_sigma']
        calc
          _ = ∑' i : I 0, w 0 i * (∏ j : Fin n, ∑' k : I j.succ, w j.succ k) := by
            refine tsum_congr fun i => ?_
            have h : ∀ x : (j : Fin n) → I j.succ,
                (∏ j : Fin (n + 1), w j (Fin.cons (α := I) i x j)) =
                  w 0 i * (∏ j : Fin n, w j.succ (x j)) := by
              intro x
              exact Fin.prod_univ_succ (fun j => w j (Fin.cons (α := I) i x j))
            change (∑' x : (j : Fin n) → I j.succ, ∏ j : Fin (n + 1),
              w j (Fin.cons (α := I) i x j)) = _
            rw [tsum_congr h, ENNReal.tsum_mul_left,
              ih (fun j => I j.succ) (fun j k => w j.succ k)]
          _ = _ := by rw [ENNReal.tsum_mul_right, Fin.prod_univ_succ]

/-- The arithmetic part of weighted orbit-stabilizer, expressed for a
map whose fibres are finite. The domain and quotient may be infinite.
The geometric application must separately identify each fibre with an
orbit, and its stabilizer with the refined automorphism group. -/
theorem tsum_weighted_fibres {X : Type u} {Y : Type v}
    (q : X → Y) [∀ y : Y, Fintype {x : X // q x = y}]
    (w : Y → ℝ≥0∞) (a : Y → ℕ) (g : ℕ)
    (hn : ∀ y, Fintype.card {x : X // q x = y} ≠ 0)
    (hcard : ∀ y, Fintype.card {x : X // q x = y} * a y = g) :
    (∑' y, w y / (a y : ℝ≥0∞)) =
      (∑' x, w (q x)) / (g : ℝ≥0∞) := by
  have hsum : (∑' x, w (q x)) =
      ∑' y, (Fintype.card {x : X // q x = y} : ℝ≥0∞) * w y := by
    rw [← (Equiv.sigmaFiberEquiv q).tsum_eq (fun x => w (q x)),
      ENNReal.tsum_sigma']
    refine tsum_congr fun y => ?_
    rw [tsum_fintype]
    calc
      _ = ∑ _x : {x : X // q x = y}, w y :=
        Finset.sum_congr rfl fun x _ => congrArg w x.property
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  let n := Fintype.card {x : X // q x = y}
  have hn' : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (hn y)
  have he : n * a y = g := hcard y
  change w y / (a y : ℝ≥0∞) = ((n : ℝ≥0∞) * w y) * (g : ℝ≥0∞)⁻¹
  rw [← he, Nat.cast_mul, ENNReal.mul_inv (Or.inl hn')
    (Or.inl (ENNReal.natCast_ne_top _)), div_eq_mul_inv]
  calc
    w y * (a y : ℝ≥0∞)⁻¹ =
        ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) * (w y * (a y : ℝ≥0∞)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hn' (ENNReal.natCast_ne_top _), one_mul]
    _ = _ := by ac_rfl



/-- The core's mutual-instance equivalence is exactly the configuration
quotient, not a coarser observational relation. Extend the injective
renaming of the finite occurring variables to a permutation of Nat. -/
theorem configuration_eq_of_clauseVariant {Symbol : Type v}
    {L K : Clause Symbol} (h : Clause.Variant L K) :
    Configuration.mk L = Configuration.mk K := by
  classical
  obtain ⟨⟨ρ, hρ⟩, ⟨σ, hσ⟩⟩ := h
  let θ : Nat → Term Symbol := fun x => (ρ x).subst σ
  have hθ : (L.subst θ).Perm L := by
    have he : L.subst θ = (L.subst ρ).subst σ := (Clause.subst_subst ρ σ L).symm
    rw [he]
    exact (hρ.map (Item.subst σ)).trans hσ
  obtain ⟨hvar, hinj⟩ := Clause.renamed_of_perm hθ
  have hρvar : ∀ x ∈ L.vars, ∃ y, ρ x = .var y := by
    intro x hx
    obtain ⟨y, hy⟩ := hvar x hx
    cases hρx : ρ x with
    | var z => exact ⟨z, rfl⟩
    | symbol s => simp [θ, hρx] at hy
    | pair a b => simp [θ, hρx] at hy
  let g : ℕ → ℕ := fun x => match ρ x with
    | .var y => y
    | _ => 0
  have hg : ∀ x ∈ L.vars, ρ x = .var (g x) := by
    intro x hx
    obtain ⟨y, hy⟩ := hρvar x hx
    simp [g, hy]
  let S := varSet L
  let V := S ∪ S.image g
  have hS : S ⊆ V := Finset.subset_union_left
  have hV : ∀ x ∈ S, g x ∈ V := fun x hx =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem g hx)
  have hi : Set.InjOn g S := by
    intro x hx y hy he
    have hx' : x ∈ L.vars := Clause.mem_vars.2 (mem_varSet.1 hx)
    have hy' : y ∈ L.vars := Clause.mem_vars.2 (mem_varSet.1 hy)
    apply hinj x hx' y hy'
    simp only [θ, hg x hx', hg y hy', he]
  obtain ⟨p, hp, _⟩ := exists_perm_extend hS hV hi
  apply Configuration.mk_eq_mk.2
  refine ⟨p, ?_⟩
  have hm : L.map (Item.rename p) = L.subst ρ := by
    unfold Clause.subst
    apply List.map_congr_left
    intro e he
    apply Item.subst_congr
    intro x hx
    have hx' := Clause.mem_vars.2 ⟨e, he, hx⟩
    have hSx : x ∈ S := mem_varSet.2 ⟨e, he, hx⟩
    rw [hg x hx', hp x hSx]
  rw [hm]
  exact hρ

theorem configuration_eq_iff_clauseVariant {Symbol : Type v}
    {L K : Clause Symbol} :
    Configuration.mk L = Configuration.mk K ↔ Clause.Variant L K :=
  ⟨fun h => (Configuration.mk_eq_mk.1 h).clauseVariant,
    configuration_eq_of_clauseVariant⟩

/-- The residual configuration of a native accepted execution class
is independent of its chosen numbered representative. -/
theorem residualConfiguration_mk {ι : Type u} {Symbol : Type v}
    [DecidableEq Symbol] (P : ι → Clause Symbol) (A : Symbol → Prop)
    (δ : TranscendentalSyntax.Interaction ι) (h : δ.Accepted P A .closed) :
    Configuration.mk (Execution.resolvent P A .closed (Execution.mk P A .closed δ h)) =
      Configuration.mk (δ.resolvent P) :=
  configuration_eq_of_clauseVariant (Execution.resolvent_mk_variant h)

namespace SourceRefinement

variable {ι : Type u} {κ : Type v} {Symbol : Type*}

/-- Collapse source indices while preserving the entire occurrence graph.
Even if the map identifies two indices, instances and positions remain
distinct. -/
def collapseIndices (f : ι → κ) (δ : TranscendentalSyntax.Interaction ι) :
    TranscendentalSyntax.Interaction κ :=
  ⟨δ.instances.map f, δ.links⟩

theorem collapse_links (f : ι → κ) (δ : TranscendentalSyntax.Interaction ι) :
    (collapseIndices f δ).links = δ.links := rfl

theorem collapse_item (f : ι → κ) (Q : κ → Clause Symbol)
    (δ : TranscendentalSyntax.Interaction ι) (o : Occurrence) :
    (collapseIndices f δ).item Q o = δ.item (Q ∘ f) o := by
  simp only [TranscendentalSyntax.Interaction.item, collapseIndices, List.getElem?_map]
  cases δ.instances[o.inst]? <;> rfl

theorem collapse_literal (f : ι → κ) (Q : κ → Clause Symbol)
    (δ : TranscendentalSyntax.Interaction ι) (o : Occurrence) :
    (collapseIndices f δ).literal Q o = δ.literal (Q ∘ f) o := by
  simp only [TranscendentalSyntax.Interaction.literal, collapse_item]

theorem collapse_occurrences (f : ι → κ) (Q : κ → Clause Symbol)
    (δ : TranscendentalSyntax.Interaction ι) :
    (collapseIndices f δ).occurrences Q = δ.occurrences (Q ∘ f) := by
  simp only [TranscendentalSyntax.Interaction.occurrences, collapseIndices,
    List.length_map, List.getElem?_map]
  apply congrArg (fun g => (List.range δ.instances.length).flatMap g)
  funext n
  cases δ.instances[n]? <;> rfl

theorem collapse_unlinked (f : ι → κ) (Q : κ → Clause Symbol)
    (δ : TranscendentalSyntax.Interaction ι) :
    (collapseIndices f δ).unlinked Q = δ.unlinked (Q ∘ f) := by
  simp only [TranscendentalSyntax.Interaction.unlinked, collapse_occurrences,
    TranscendentalSyntax.Interaction.endpoints, collapse_links]

theorem collapse_equations (f : ι → κ) (Q : κ → Clause Symbol)
    (δ : TranscendentalSyntax.Interaction ι) :
    (collapseIndices f δ).equations Q = δ.equations (Q ∘ f) := by
  simp only [TranscendentalSyntax.Interaction.equations,
    TranscendentalSyntax.Interaction.argument, collapse_links, collapse_literal]

/-- Exact equality of list residuals, not just variants: index collapse
does not change instance numbers, equations or the selected unifier. -/
theorem collapse_resolvent [DecidableEq Symbol] (f : ι → κ)
    (Q : κ → Clause Symbol) (δ : TranscendentalSyntax.Interaction ι) :
    (collapseIndices f δ).resolvent Q = δ.resolvent (Q ∘ f) := by
  have hu : (collapseIndices f δ).unifier Q = δ.unifier (Q ∘ f) := by
    exact TranscendentalSyntax.Interaction.unifier_congr
      (collapse_equations f Q δ)
  simp only [TranscendentalSyntax.Interaction.resolvent,
    TranscendentalSyntax.Interaction.resolventWith, hu, collapse_unlinked, collapse_item]

theorem collapse_reaches_iff (f : ι → κ) (δ : TranscendentalSyntax.Interaction ι)
    (n m : ℕ) : (collapseIndices f δ).Reaches n m ↔ δ.Reaches n m := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ ha ih => exact .tail ih ha
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ ha ih => exact .tail ih ha

/-- Closed acceptance is preserved and reflected for exactly shared
clause representatives. This cannot be asserted for arbitrary
completion policies depending on the global source family. -/
theorem collapse_accepted_iff (f : ι → κ) (Q : κ → Clause Symbol)
    (A : Symbol → Prop) (δ : TranscendentalSyntax.Interaction ι) :
    (collapseIndices f δ).Accepted Q A .closed ↔
      δ.Accepted (Q ∘ f) A .closed := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_, h.admissible.disjoint, ?_⟩, ?_, ?_⟩
    · intro he
      apply h.admissible.nonempty
      simp [collapseIndices, he]
    · simpa only [collapse_links, collapse_literal] using h.admissible.complementary
    · intro n hn
      exact (collapse_reaches_iff f δ 0 n).1
        (h.admissible.connected n (by simpa [collapseIndices] using hn))
    · simpa only [TranscendentalSyntax.Interaction.Solvable, collapse_equations] using h.solvable
    · simpa only [TranscendentalSyntax.Interaction.Complete, Completion.Requires,
        collapse_literal, TranscendentalSyntax.Interaction.endpoints, collapse_links] using h.complete
  · intro h
    refine ⟨⟨?_, ?_, h.admissible.disjoint, ?_⟩, ?_, ?_⟩
    · intro he
      apply h.admissible.nonempty
      simpa [collapseIndices] using he
    · simpa only [collapse_links, collapse_literal] using h.admissible.complementary
    · intro n hn
      exact (collapse_reaches_iff f δ 0 n).2
        (h.admissible.connected n (by simpa [collapseIndices] using hn))
    · simpa only [TranscendentalSyntax.Interaction.Solvable, collapse_equations] using h.solvable
    · simpa only [TranscendentalSyntax.Interaction.Complete, Completion.Requires,
        collapse_literal, TranscendentalSyntax.Interaction.endpoints, collapse_links] using h.complete


/-- The instance positions before and after collapsing indices are
canonically the same finite set. -/
def collapsePositions (f : ι → κ) (δ : TranscendentalSyntax.Interaction ι) :
    Fin δ.instances.length ≃ Fin (collapseIndices f δ).instances.length :=
  finCongr (by simp [collapseIndices])

@[simp] theorem collapsePositions_val (f : ι → κ) (δ : TranscendentalSyntax.Interaction ι)
    (n : Fin δ.instances.length) : (collapsePositions f δ n).val = n.val := rfl

@[simp] theorem collapsePositions_symm_val (f : ι → κ) (δ : TranscendentalSyntax.Interaction ι)
    (n : Fin (collapseIndices f δ).instances.length) :
    ((collapsePositions f δ).symm n).val = n.val := rfl

theorem collapse_get (f : ι → κ) (δ : TranscendentalSyntax.Interaction ι)
    (n : Fin (collapseIndices f δ).instances.length) :
    (collapseIndices f δ).instances.get n =
      f (δ.instances.get ((collapsePositions f δ).symm n)) := by
  have hn : n.val < δ.instances.length := by
    simpa only [collapseIndices, List.length_map] using n.isLt
  change (δ.instances.map f)[n.val] = f (δ.instances[n.val]'hn)
  rw [List.getElem_map]

/-- Every refined isomorphism induces a collapsed isomorphism. -/
def collapseIso (f : ι → κ) {δ ε : TranscendentalSyntax.Interaction ι}
    (e : InstanceIso δ ε) : InstanceIso (collapseIndices f δ) (collapseIndices f ε) where
  toEquiv := (collapsePositions f δ).symm.trans
    (e.toEquiv.trans (collapsePositions f ε))
  index_eq n := by
    have h := e.index_eq ((collapsePositions f δ).symm n)
    change (collapseIndices f ε).instances.get
      (collapsePositions f ε (e.toEquiv ((collapsePositions f δ).symm n))) =
      (collapseIndices f δ).instances.get n
    rw [collapse_get, collapse_get, Equiv.symm_apply_apply]
    exact congrArg f h
  linked_iff n m p q := by
    exact e.linked_iff ((collapsePositions f δ).symm n)
      ((collapsePositions f δ).symm m) p q

/-- The original index assignment, viewed on the collapsed positions. -/
def originalIndex (f : ι → κ) (δ : TranscendentalSyntax.Interaction ι)
    (n : Fin (collapseIndices f δ).instances.length) : ι :=
  δ.instances.get ((collapsePositions f δ).symm n)

/-- A collapsed isomorphism lifts exactly when it preserves the original
source indices. The occurrence graph condition is already supplied
by the collapsed isomorphism. -/
def liftIso (f : ι → κ) {δ ε : TranscendentalSyntax.Interaction ι}
    (e : InstanceIso (collapseIndices f δ) (collapseIndices f ε))
    (h : ∀ n, originalIndex f ε (e.toEquiv n) = originalIndex f δ n) :
    InstanceIso δ ε where
  toEquiv := (collapsePositions f δ).trans
    (e.toEquiv.trans (collapsePositions f ε).symm)
  index_eq n := by
    have hn := h (collapsePositions f δ n)
    change ε.instances.get ((collapsePositions f ε).symm
      (e.toEquiv (collapsePositions f δ n))) = δ.instances.get n
    simpa only [originalIndex, Equiv.symm_apply_apply] using hn
  linked_iff n m p q := by
    exact e.linked_iff (collapsePositions f δ n) (collapsePositions f δ m) p q

/-- Refined isomorphisms are precisely collapsed isomorphisms preserving
the original index assignment. This is the stabilizer identification
for automorphisms, before passing to orbit classes. -/
def refinementIsoEquiv (f : ι → κ) (δ ε : TranscendentalSyntax.Interaction ι) :
    InstanceIso δ ε ≃
      {e : InstanceIso (collapseIndices f δ) (collapseIndices f ε) //
        ∀ n, originalIndex f ε (e.toEquiv n) = originalIndex f δ n} where
  toFun e := ⟨collapseIso f e, fun n => by
    have h : ε.instances.get (e.toEquiv ((collapsePositions f δ).symm n)) =
        δ.instances.get ((collapsePositions f δ).symm n) :=
      e.index_eq ((collapsePositions f δ).symm n)
    simpa only [originalIndex, collapseIso, Equiv.trans_apply, Equiv.symm_apply_apply]
      using h⟩
  invFun e := liftIso f e.1 e.2
  left_inv e := by
    apply InstanceIso.ext
    apply Equiv.ext
    intro n
    simp [collapseIso, liftIso]
  right_inv e := by
    apply Subtype.ext
    apply InstanceIso.ext
    apply Equiv.ext
    intro n
    simp [collapseIso, liftIso]

/-- The automorphism order of a refinement is the cardinality of the
assignment-preserving automorphisms of its collapse. -/
theorem refined_autCard (f : ι → κ) (δ : TranscendentalSyntax.Interaction ι) :
    InstanceIso.autCard δ =
      Nat.card {e : InstanceIso (collapseIndices f δ) (collapseIndices f δ) //
        ∀ n, originalIndex f δ (e.toEquiv n) = originalIndex f δ n} :=
  Nat.card_congr (refinementIsoEquiv f δ δ)


/-- Collapse of source indices descends to actual native closed execution
classes, not just to ordered representatives. -/
def collapseClass (f : ι → κ) (Q : κ → Clause Symbol) (A : Symbol → Prop) :
    Execution (Q ∘ f) A .closed → Execution Q A .closed :=
  Quotient.lift
    (fun δ : {δ : TranscendentalSyntax.Interaction ι //
        δ.Accepted (Q ∘ f) A .closed} =>
      Execution.mk Q A .closed (collapseIndices f δ.1)
        ((collapse_accepted_iff f Q A δ.1).2 δ.2))
    (fun δ ε h => by
      apply Quotient.sound
      obtain ⟨e⟩ := (isomorphic_iff_nonempty_instanceIso
        (linksAtInstances_of_admissible δ.2.admissible)
        (linksAtInstances_of_admissible ε.2.admissible)).1 h
      exact (isomorphic_iff_nonempty_instanceIso
        (linksAtInstances_of_admissible ((collapse_accepted_iff f Q A δ.1).2 δ.2).admissible)
        (linksAtInstances_of_admissible ((collapse_accepted_iff f Q A ε.1).2 ε.2).admissible)).2
          ⟨collapseIso f e⟩)

theorem collapseClass_mk (f : ι → κ) (Q : κ → Clause Symbol)
    (A : Symbol → Prop) (δ : TranscendentalSyntax.Interaction ι)
    (h : δ.Accepted (Q ∘ f) A .closed) :
    collapseClass f Q A (Execution.mk (Q ∘ f) A .closed δ h) =
      Execution.mk Q A .closed (collapseIndices f δ)
        ((collapse_accepted_iff f Q A δ).2 h) := rfl

/-- Assignments of actual source indices to the numbered vertices of a
fixed collapsed interaction. The choice types can be infinite or empty. -/
abbrev Assignments (f : ι → κ) (γ : TranscendentalSyntax.Interaction κ) :=
  (n : Fin γ.instances.length) → {i : ι // f i = γ.instances[n]}

/-- Realize an assignment without changing any links. -/
def realize (f : ι → κ) (γ : TranscendentalSyntax.Interaction κ)
    (x : Assignments f γ) : TranscendentalSyntax.Interaction ι :=
  ⟨List.ofFn (fun n => (x n).1), γ.links⟩

/-- Every assignment collapses back to exactly the prescribed numbered
interaction, not merely an isomorphic graph. -/
theorem collapse_realize (f : ι → κ) (γ : TranscendentalSyntax.Interaction κ)
    (x : Assignments f γ) : collapseIndices f (realize f γ x) = γ := by
  have h : (List.ofFn (fun n => (x n).1)).map f = γ.instances := by
    rw [List.map_ofFn]
    have hf : (fun n : Fin γ.instances.length => f (x n).1) = γ.instances.get :=
      funext fun n => (x n).2
    change List.ofFn (fun n => f (x n).1) = γ.instances
    rw [hf, List.ofFn_get]
  cases γ
  simp only [realize, collapseIndices] at h ⊢
  rw [h]

/-- Every assignment above an accepted collapsed interaction is
accepted; the source refinement imposes no further solvability or
closure constraint. -/
theorem realize_accepted (f : ι → κ) (Q : κ → Clause Symbol)
    (A : Symbol → Prop) (γ : TranscendentalSyntax.Interaction κ)
    (hγ : γ.Accepted Q A .closed) (x : Assignments f γ) :
    (realize f γ x).Accepted (Q ∘ f) A .closed := by
  apply (collapse_accepted_iff f Q A (realize f γ x)).1
  rw [collapse_realize]
  exact hγ

/-- Assignment realization lands in the exact fibre over the collapsed
class. Surjectivity onto that fibre still requires transporting
assignments along a collapsed isomorphism. -/
def assignmentClass (f : ι → κ) (Q : κ → Clause Symbol)
    (A : Symbol → Prop) (γ : TranscendentalSyntax.Interaction κ)
    (hγ : γ.Accepted Q A .closed) (x : Assignments f γ) :
    {c : Execution (Q ∘ f) A .closed //
      collapseClass f Q A c = Execution.mk Q A .closed γ hγ} :=
  ⟨Execution.mk (Q ∘ f) A .closed (realize f γ x)
    (realize_accepted f Q A γ hγ x), by
      rw [collapseClass_mk]
      apply Quotient.sound
      change TranscendentalSyntax.Interaction.Isomorphic
        (collapseIndices f (realize f γ x)) γ
      rw [collapse_realize]
      exact TranscendentalSyntax.Interaction.Isomorphic.refl γ⟩


/-- The numbered vertices of a realization are the numbered vertices
of its prescribed collapsed skeleton. -/
def realizePositions (f : ι → κ) (γ : TranscendentalSyntax.Interaction κ)
    (x : Assignments f γ) :
    Fin γ.instances.length ≃ Fin (realize f γ x).instances.length :=
  finCongr (by simp [realize])

theorem realize_index (f : ι → κ) (γ : TranscendentalSyntax.Interaction κ)
    (x : Assignments f γ) (n : Fin γ.instances.length) :
    (realize f γ x).instances.get (realizePositions f γ x n) = (x n).1 := by
  change (List.ofFn (fun k => (x k).1))[n.val] = (x n).1
  simp

theorem collapsed_index (f : ι → κ) (δ : TranscendentalSyntax.Interaction ι)
    (n : Fin (collapseIndices f δ).instances.length) :
    f (originalIndex f δ n) = (collapseIndices f δ).instances[n] := by
  exact (collapse_get f δ n).symm

/-- Transport the index assignment of an arbitrary refinement to a
chosen numbered representative of its collapsed class. -/
def assignmentAlong (f : ι → κ) (δ : TranscendentalSyntax.Interaction ι)
    (γ : TranscendentalSyntax.Interaction κ)
    (e : InstanceIso (collapseIndices f δ) γ) : Assignments f γ :=
  fun n => ⟨originalIndex f δ (e.toEquiv.symm n), by
    rw [collapsed_index f δ]
    have h := e.index_eq (e.toEquiv.symm n)
    simpa only [Equiv.apply_symm_apply] using h.symm⟩

/-- The transported assignment realizes an interaction isomorphic to
the original refinement. -/
def isoRealizeAlong (f : ι → κ) (δ : TranscendentalSyntax.Interaction ι)
    (γ : TranscendentalSyntax.Interaction κ)
    (e : InstanceIso (collapseIndices f δ) γ) :
    InstanceIso δ (realize f γ (assignmentAlong f δ γ e)) where
  toEquiv := (collapsePositions f δ).trans
    (e.toEquiv.trans (realizePositions f γ (assignmentAlong f δ γ e)))
  index_eq n := by
    change (realize f γ (assignmentAlong f δ γ e)).instances.get
      (realizePositions f γ (assignmentAlong f δ γ e) (e.toEquiv (collapsePositions f δ n))) =
      δ.instances.get n
    exact (realize_index f γ _ _).trans (by
      simp only [assignmentAlong, originalIndex, Equiv.symm_apply_apply])
  linked_iff n m p q :=
    e.linked_iff (collapsePositions f δ n) (collapsePositions f δ m) p q

/-- Every class in the fibre of source collapse is realized by an
assignment on the chosen collapsed representative. -/
theorem assignmentClass_surjective (f : ι → κ) (Q : κ → Clause Symbol)
    (A : Symbol → Prop) (γ : TranscendentalSyntax.Interaction κ)
    (hγ : γ.Accepted Q A .closed) :
    Function.Surjective (assignmentClass f Q A γ hγ) := by
  intro c
  let δ := Execution.rep (Q ∘ f) A .closed c.1
  have hδ : δ.Accepted (Q ∘ f) A .closed :=
    Execution.rep_accepted (Q ∘ f) A .closed c.1
  have hc : Execution.mk (Q ∘ f) A .closed δ hδ = c.1 :=
    Execution.mk_out (Q ∘ f) A .closed c.1
  have he : Execution.mk Q A .closed (collapseIndices f δ)
      ((collapse_accepted_iff f Q A δ).2 hδ) =
        Execution.mk Q A .closed γ hγ := by
    rw [← collapseClass_mk f Q A δ hδ, hc]
    exact c.2
  have hiso : TranscendentalSyntax.Interaction.Isomorphic (collapseIndices f δ) γ :=
    Quotient.exact he
  obtain ⟨e⟩ := (isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_of_admissible ((collapse_accepted_iff f Q A δ).2 hδ).admissible)
    (linksAtInstances_of_admissible hγ.admissible)).1 hiso
  refine ⟨assignmentAlong f δ γ e, Subtype.ext ?_⟩
  change Execution.mk (Q ∘ f) A .closed (realize f γ (assignmentAlong f δ γ e))
    (realize_accepted f Q A γ hγ _) = c.1
  rw [← hc]
  apply Quotient.sound
  exact ⟨(isoRealizeAlong f δ γ e).symm.toIso
    (linksAtInstances_of_admissible (realize_accepted f Q A γ hγ _).admissible)
    (linksAtInstances_of_admissible hδ.admissible)⟩

/-- If an automorphism of the collapsed skeleton transports one
assignment to another, their realizations are isomorphic. -/
def realizeIso (f : ι → κ) (γ : TranscendentalSyntax.Interaction κ)
    (x y : Assignments f γ) (e : InstanceIso γ γ)
    (h : ∀ n, (y (e.toEquiv n)).1 = (x n).1) :
    InstanceIso (realize f γ x) (realize f γ y) where
  toEquiv := (realizePositions f γ x).symm.trans
    (e.toEquiv.trans (realizePositions f γ y))
  index_eq n := by
    change (realize f γ y).instances.get
      (realizePositions f γ y (e.toEquiv ((realizePositions f γ x).symm n))) =
      (realize f γ x).instances.get n
    have he := realize_index f γ x ((realizePositions f γ x).symm n)
    have he' : (realize f γ x).instances.get n = (x ((realizePositions f γ x).symm n)).1 := by
      simpa only [Equiv.apply_symm_apply] using he
    exact (realize_index f γ y _).trans ((h _).trans he'.symm)
  linked_iff n m p q :=
    e.linked_iff ((realizePositions f γ x).symm n)
      ((realizePositions f γ x).symm m) p q

/-- Read a refined isomorphism as an equality between two assignments
on the transported numbered positions. -/
private theorem transported_index (f : ι → κ)
    (γ : TranscendentalSyntax.Interaction κ) (x y : Assignments f γ)
    (e : InstanceIso (realize f γ x) (realize f γ y))
    (n : Fin γ.instances.length) :
    (y ((realizePositions f γ y).symm
      (e.toEquiv (realizePositions f γ x n)))).1 = (x n).1 := by
  let m := e.toEquiv (realizePositions f γ x n)
  have he : (realize f γ y).instances.get m =
      (realize f γ x).instances.get (realizePositions f γ x n) :=
    e.index_eq (realizePositions f γ x n)
  have hy : (realize f γ y).instances.get
      (realizePositions f γ y ((realizePositions f γ y).symm m)) =
      (y ((realizePositions f γ y).symm m)).1 :=
    realize_index f γ y _
  rw [Equiv.apply_symm_apply] at hy
  exact hy.symm.trans (he.trans (realize_index f γ x n))

/-- Conversely, a refined isomorphism determines a skeleton
automorphism and transports the two assignments. -/
def skeletonIso (f : ι → κ) (γ : TranscendentalSyntax.Interaction κ)
    (x y : Assignments f γ) (e : InstanceIso (realize f γ x) (realize f γ y)) :
    InstanceIso γ γ where
  toEquiv := (realizePositions f γ x).trans
    (e.toEquiv.trans (realizePositions f γ y).symm)
  index_eq n := by
    let m := (realizePositions f γ y).symm (e.toEquiv (realizePositions f γ x n))
    change γ.instances.get m = γ.instances.get n
    exact (y m).2.symm.trans ((congrArg f (transported_index f γ x y e n)).trans (x n).2)
  linked_iff n m p q :=
    e.linked_iff (realizePositions f γ x n) (realizePositions f γ x m) p q

theorem skeletonIso_preserves (f : ι → κ) (γ : TranscendentalSyntax.Interaction κ)
    (x y : Assignments f γ) (e : InstanceIso (realize f γ x) (realize f γ y))
    (n : Fin γ.instances.length) :
    (y ((skeletonIso f γ x y e).toEquiv n)).1 = (x n).1 :=
  transported_index f γ x y e n

/-- The equality relation in the fibre is exactly the orbit relation
of the automorphisms of the collapsed skeleton acting on assignments. -/
theorem assignmentClass_eq_iff (f : ι → κ) (Q : κ → Clause Symbol)
    (A : Symbol → Prop) (γ : TranscendentalSyntax.Interaction κ)
    (hγ : γ.Accepted Q A .closed) (x y : Assignments f γ) :
    assignmentClass f Q A γ hγ x = assignmentClass f Q A γ hγ y ↔
      ∃ e : InstanceIso γ γ, ∀ n, (y (e.toEquiv n)).1 = (x n).1 := by
  let hx := realize_accepted f Q A γ hγ x
  let hy := realize_accepted f Q A γ hγ y
  constructor
  · intro h
    have he : Execution.mk (Q ∘ f) A .closed (realize f γ x) hx =
        Execution.mk (Q ∘ f) A .closed (realize f γ y) hy :=
      congrArg Subtype.val h
    obtain ⟨e⟩ := (isomorphic_iff_nonempty_instanceIso
      (linksAtInstances_of_admissible hx.admissible)
      (linksAtInstances_of_admissible hy.admissible)).1 (Quotient.exact he)
    exact ⟨skeletonIso f γ x y e, skeletonIso_preserves f γ x y e⟩
  · rintro ⟨e, he⟩
    apply Subtype.ext
    change Execution.mk (Q ∘ f) A .closed (realize f γ x) hx =
      Execution.mk (Q ∘ f) A .closed (realize f γ y) hy
    apply Quotient.sound
    exact ⟨(realizeIso f γ x y e he).toIso
      (linksAtInstances_of_admissible hx.admissible)
      (linksAtInstances_of_admissible hy.admissible)⟩


/-- Isomorphisms of realizations correspond to automorphisms of their
common skeleton transporting one assignment to the other. -/
def realizeIsoEquiv (f : ι → κ) (γ : TranscendentalSyntax.Interaction κ)
    (x y : Assignments f γ) :
    InstanceIso (realize f γ x) (realize f γ y) ≃
      {e : InstanceIso γ γ // ∀ n, (y (e.toEquiv n)).1 = (x n).1} where
  toFun e := ⟨skeletonIso f γ x y e, skeletonIso_preserves f γ x y e⟩
  invFun e := realizeIso f γ x y e.1 e.2
  left_inv e := by
    apply InstanceIso.ext
    apply Equiv.ext
    intro n
    simp [realizeIso, skeletonIso]
  right_inv e := by
    apply Subtype.ext
    apply InstanceIso.ext
    apply Equiv.ext
    intro n
    simp [realizeIso, skeletonIso]

/-- For the prescribed skeleton, its assignment stabilizer counts
the actual automorphisms of the realization. -/
theorem realize_autCard (f : ι → κ) (γ : TranscendentalSyntax.Interaction κ)
    (x : Assignments f γ) :
    InstanceIso.autCard (realize f γ x) =
      Nat.card {e : InstanceIso γ γ // ∀ n, (x (e.toEquiv n)).1 = (x n).1} :=
  Nat.card_congr (realizeIsoEquiv f γ x x)

/-- The weight of a realization is the product of the weights at
the vertices of its prescribed skeleton. -/
theorem realize_weight (f : ι → κ) (γ : TranscendentalSyntax.Interaction κ)
    (w : ι → ℝ≥0∞) (x : Assignments f γ) :
    interactionWeight w (realize f γ x) = ∏ n, w (x n).1 := by
  unfold interactionWeight realize
  rw [List.map_ofFn]
  change (List.ofFn (fun n => w (x n).1)).prod = _
  exact List.prod_ofFn

/-- Transport an assignment by an automorphism of the skeleton.
The inverse permutation makes this a left action. -/
def transportAssignment (f : ι → κ) (γ : TranscendentalSyntax.Interaction κ)
    (e : InstanceIso γ γ) (x : Assignments f γ) : Assignments f γ :=
  fun n => ⟨(x (e.toEquiv.symm n)).1, by
    have h := e.index_eq (e.toEquiv.symm n)
    have he : γ.instances[n] = γ.instances[e.toEquiv.symm n] := by
      simpa only [Equiv.apply_symm_apply] using h
    exact (x (e.toEquiv.symm n)).2.trans he.symm⟩

theorem transportAssignment_apply (f : ι → κ) (γ : TranscendentalSyntax.Interaction κ)
    (e : InstanceIso γ γ) (x : Assignments f γ) (n : Fin γ.instances.length) :
    (transportAssignment f γ e x (e.toEquiv n)).1 = (x n).1 := by
  exact congrArg (fun k => (x k).1) (e.toEquiv.symm_apply_apply n)

theorem transportAssignment_eq_iff (f : ι → κ) (γ : TranscendentalSyntax.Interaction κ)
    (e : InstanceIso γ γ) (x y : Assignments f γ) :
    transportAssignment f γ e x = y ↔
      ∀ n, (y (e.toEquiv n)).1 = (x n).1 := by
  constructor
  · intro h n
    rw [← h, transportAssignment_apply]
  · intro h
    funext n
    apply Subtype.ext
    have he := h (e.toEquiv.symm n)
    exact he.symm.trans
      (congrArg (fun k => (y k).1) (e.toEquiv.apply_symm_apply n))

/-- Every assignment over the same execution class is the transport
of a chosen assignment by a skeleton automorphism. -/
theorem assignmentClass_eq_iff_transport (f : ι → κ)
    (Q : κ → Clause Symbol) (A : Symbol → Prop)
    (γ : TranscendentalSyntax.Interaction κ) (hγ : γ.Accepted Q A .closed)
    (x y : Assignments f γ) :
    assignmentClass f Q A γ hγ x = assignmentClass f Q A γ hγ y ↔
      ∃ e : InstanceIso γ γ, transportAssignment f γ e x = y := by
  rw [assignmentClass_eq_iff]
  exact ⟨fun ⟨e, h⟩ => ⟨e, (transportAssignment_eq_iff f γ e x y).2 h⟩,
    fun ⟨e, h⟩ => ⟨e, (transportAssignment_eq_iff f γ e x y).1 h⟩⟩


section OrbitCounting

variable (f : ι → κ) (γ : TranscendentalSyntax.Interaction κ)

/-- The skeleton automorphisms act by transport of assignments.
This is local to the counting argument, rather than a global instance
on the dependent function type of assignments. -/
local instance assignmentAction : MulAction (InstanceIso γ γ) (Assignments f γ) where
  smul := transportAssignment f γ
  one_smul x := by
    funext n
    apply Subtype.ext
    rfl
  mul_smul e d x := by
    funext n
    apply Subtype.ext
    rfl

theorem assignmentClass_eq_iff_orbit (Q : κ → Clause Symbol) (A : Symbol → Prop)
    (hγ : γ.Accepted Q A .closed) (x y : Assignments f γ) :
    assignmentClass f Q A γ hγ y = assignmentClass f Q A γ hγ x ↔
      y ∈ MulAction.orbit (InstanceIso γ γ) x := by
  rw [eq_comm, assignmentClass_eq_iff_transport, MulAction.mem_orbit_iff]
  rfl

theorem realize_autCard_stabilizer (x : Assignments f γ) :
    InstanceIso.autCard (realize f γ x) =
      Nat.card (MulAction.stabilizer (InstanceIso γ γ) x) := by
  rw [realize_autCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun e => by
    have h : e ∈ MulAction.stabilizer (InstanceIso γ γ) x ↔
        transportAssignment f γ e x = x :=
      MulAction.mem_stabilizer_iff
    exact ((transportAssignment_eq_iff f γ e x x).symm).trans h.symm)

/-- Every fibre of the assignment-to-class map is finite, although
the assignment space itself can be infinite. -/
theorem finite_assignment_fibre (Q : κ → Clause Symbol) (A : Symbol → Prop)
    (hγ : γ.Accepted Q A .closed)
    (c : {c : Execution (Q ∘ f) A .closed //
      collapseClass f Q A c = Execution.mk Q A .closed γ hγ}) :
    Finite {x : Assignments f γ // assignmentClass f Q A γ hγ x = c} := by
  obtain ⟨x, rfl⟩ := assignmentClass_surjective f Q A γ hγ c
  let e := Equiv.subtypeEquivRight
    (fun y => assignmentClass_eq_iff_orbit f γ Q A hγ x y)
  exact Finite.of_surjective
    (fun g : InstanceIso γ γ => e.symm ⟨g • x, MulAction.mem_orbit_iff.2 ⟨g, rfl⟩⟩)
    (fun y => by
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (e y).2
      refine ⟨g, e.injective ?_⟩
      apply Subtype.ext
      exact hg)

/-- Orbit–stabilizer for the actual assignment map, at a chosen
realization. No assumption that the source-index map is surjective. -/
theorem card_assignment_fibre_mul (Q : κ → Clause Symbol) (A : Symbol → Prop)
    (hγ : γ.Accepted Q A .closed) (x : Assignments f γ) :
    Nat.card {y : Assignments f γ //
      assignmentClass f Q A γ hγ y = assignmentClass f Q A γ hγ x} *
      InstanceIso.autCard (realize f γ x) = InstanceIso.autCard γ := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight
    (fun y => assignmentClass_eq_iff_orbit f γ Q A hγ x y)),
    realize_autCard_stabilizer]
  change (MulAction.orbit (InstanceIso γ γ) x).ncard *
      Nat.card (MulAction.stabilizer (InstanceIso γ γ) x) =
      Nat.card (InstanceIso γ γ)
  rw [← MulAction.index_stabilizer, mul_comm, Subgroup.card_mul_index]

end OrbitCounting

/-- Reading the representative of a native execution class preserves
the weight of a chosen accepted realization. -/
theorem assignmentClass_weight (f : ι → κ) (Q : κ → Clause Symbol)
    (A : Symbol → Prop) (γ : TranscendentalSyntax.Interaction κ)
    (hγ : γ.Accepted Q A .closed) (w : ι → ℝ≥0∞)
    (x : Assignments f γ) :
    interactionWeight w (Execution.rep (Q ∘ f) A .closed
      (assignmentClass f Q A γ hγ x).1) = ∏ n, w (x n).1 := by
  let hx := realize_accepted f Q A γ hγ x
  have he := Execution.isomorphic_rep (Q ∘ f) A .closed (realize f γ x) hx
  obtain ⟨e⟩ := (isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_of_admissible hx.admissible)
    (linksAtInstances_of_admissible (Execution.rep_accepted (Q ∘ f) A .closed _).admissible)).1 he
  exact (interactionWeight_eq e).trans (realize_weight f γ w x)

theorem assignmentClass_autCard (f : ι → κ) (Q : κ → Clause Symbol)
    (A : Symbol → Prop) (γ : TranscendentalSyntax.Interaction κ)
    (hγ : γ.Accepted Q A .closed) (x : Assignments f γ) :
    InstanceIso.autCard (Execution.rep (Q ∘ f) A .closed
      (assignmentClass f Q A γ hγ x).1) =
      InstanceIso.autCard (realize f γ x) :=
  InstanceIso.autCard_eq_of_isomorphic
    (linksAtInstances_of_admissible (realize_accepted f Q A γ hγ x).admissible)
    (linksAtInstances_of_admissible (Execution.rep_accepted (Q ∘ f) A .closed _).admissible)
    (Execution.isomorphic_rep (Q ∘ f) A .closed _ (realize_accepted f Q A γ hγ x))

/-- The weighted sum over all refined classes above a fixed collapsed
class equals the unrestricted sum over vertex assignments divided by
the order of the skeleton automorphism group.

This is the weighted orbit identity itself. The source-index map
need not be surjective, and empty assignment spaces are allowed. -/
theorem tsum_assignmentClass_weight (f : ι → κ) (Q : κ → Clause Symbol)
    (A : Symbol → Prop) (γ : TranscendentalSyntax.Interaction κ)
    (hγ : γ.Accepted Q A .closed) (w : ι → ℝ≥0∞) :
    (∑' c : {c : Execution (Q ∘ f) A .closed //
      collapseClass f Q A c = Execution.mk Q A .closed γ hγ},
      groupoidWeight w (Execution.rep (Q ∘ f) A .closed c.1)) =
    (∑' x : Assignments f γ, ∏ n, w (x n).1) /
      (InstanceIso.autCard γ : ℝ≥0∞) := by
  classical
  let Y := {c : Execution (Q ∘ f) A .closed //
    collapseClass f Q A c = Execution.mk Q A .closed γ hγ}
  let q : Assignments f γ → Y := assignmentClass f Q A γ hγ
  let p : Y → ℝ≥0∞ := fun c =>
    interactionWeight w (Execution.rep (Q ∘ f) A .closed c.1)
  let a : Y → ℕ := fun c =>
    InstanceIso.autCard (Execution.rep (Q ∘ f) A .closed c.1)
  let (c : Y) : Finite {x : Assignments f γ // q x = c} :=
    finite_assignment_fibre f γ Q A hγ c
  let (c : Y) : Fintype {x : Assignments f γ // q x = c} := Fintype.ofFinite _
  have hn (c : Y) : Fintype.card {x : Assignments f γ // q x = c} ≠ 0 := by
    obtain ⟨x, hx⟩ := assignmentClass_surjective f Q A γ hγ c
    have : Nonempty {x : Assignments f γ // q x = c} := ⟨⟨x, hx⟩⟩
    exact Nat.ne_of_gt Fintype.card_pos
  have hc (c : Y) : Fintype.card {x : Assignments f γ // q x = c} * a c =
      InstanceIso.autCard γ := by
    obtain ⟨x, hx⟩ := assignmentClass_surjective f Q A γ hγ c
    subst c
    change Fintype.card {y : Assignments f γ // q y = q x} *
      InstanceIso.autCard (Execution.rep (Q ∘ f) A .closed (q x).1) = _
    rw [← Nat.card_eq_fintype_card, assignmentClass_autCard f Q A γ hγ x]
    exact card_assignment_fibre_mul f γ Q A hγ x
  calc
    _ = ∑' c : Y, p c / (a c : ℝ≥0∞) := rfl
    _ = (∑' x : Assignments f γ, p (q x)) / (InstanceIso.autCard γ : ℝ≥0∞) :=
      tsum_weighted_fibres q p a (InstanceIso.autCard γ) hn hc
    _ = _ := by
      have he : ∀ x : Assignments f γ, p (q x) = ∏ n, w (x n).1 :=
        assignmentClass_weight f Q A γ hγ w
      rw [tsum_congr he]


/-- Aggregate weights by an arbitrary map of source indices. -/
noncomputable def aggregateWeights (f : ι → κ) (w : ι → ℝ≥0∞) : κ → ℝ≥0∞ :=
  fun j => ∑' i : {i : ι // f i = j}, w i.1

/-- **Weighted source refinement, one collapsed class.**
The total mass of the entire refined execution fibre is the weight
of the collapsed interaction with aggregated source weights. -/
theorem tsum_assignmentClass_aggregate (f : ι → κ) (Q : κ → Clause Symbol)
    (A : Symbol → Prop) (γ : TranscendentalSyntax.Interaction κ)
    (hγ : γ.Accepted Q A .closed) (w : ι → ℝ≥0∞) :
    (∑' c : {c : Execution (Q ∘ f) A .closed //
      collapseClass f Q A c = Execution.mk Q A .closed γ hγ},
      groupoidWeight w (Execution.rep (Q ∘ f) A .closed c.1)) =
    groupoidWeight (aggregateWeights f w) γ := by
  rw [tsum_assignmentClass_weight f Q A γ hγ w]
  have h := tsum_fin_dependent_product γ.instances.length
    (fun n => {i : ι // f i = γ.instances[n]}) (fun _ i => w i.1)
  change (∑' x : Assignments f γ, ∏ n, w (x n).1) /
    (InstanceIso.autCard γ : ℝ≥0∞) = _
  rw [h]
  unfold groupoidWeight interactionWeight aggregateWeights
  rw [← Fin.prod_univ_fun_getElem]
  simp only [Fin.getElem_fin]



/-- Source collapse preserves the residual configuration of the
execution class itself, not just the residual of a representative. -/
theorem collapseClass_residual [DecidableEq Symbol] (f : ι → κ)
    (Q : κ → Clause Symbol) (A : Symbol → Prop)
    (c : Execution (Q ∘ f) A .closed) :
    Configuration.mk (Execution.resolvent Q A .closed (collapseClass f Q A c)) =
      Configuration.mk (Execution.resolvent (Q ∘ f) A .closed c) := by
  induction c using Quotient.inductionOn with
  | h δ =>
    change Configuration.mk (Execution.resolvent Q A .closed
      (collapseClass f Q A (Execution.mk (Q ∘ f) A .closed δ.1 δ.2))) =
      Configuration.mk (Execution.resolvent (Q ∘ f) A .closed
        (Execution.mk (Q ∘ f) A .closed δ.1 δ.2))
    rw [collapseClass_mk, residualConfiguration_mk, residualConfiguration_mk,
      collapse_resolvent]

/-- The weighted aggregation equality on the full fibre of a native
collapsed execution class, independent of its chosen representative. -/
theorem tsum_collapseClass_aggregate (f : ι → κ) (Q : κ → Clause Symbol)
    (A : Symbol → Prop) (w : ι → ℝ≥0∞) (c₀ : Execution Q A .closed) :
    (∑' c : {c : Execution (Q ∘ f) A .closed // collapseClass f Q A c = c₀},
      groupoidWeight w (Execution.rep (Q ∘ f) A .closed c.1)) =
    groupoidWeight (aggregateWeights f w) (Execution.rep Q A .closed c₀) := by
  conv_lhs => rw [← Execution.mk_out Q A .closed c₀]
  exact tsum_assignmentClass_aggregate f Q A (Execution.rep Q A .closed c₀)
    (Execution.rep_accepted Q A .closed c₀) w

/-- Restrict collapse to executions of a fixed residual configuration. -/
def collapseResidualClass [DecidableEq Symbol] (f : ι → κ)
    (Q : κ → Clause Symbol) (A : Symbol → Prop) (C : Configuration Symbol) :
    {c : Execution (Q ∘ f) A .closed //
      Configuration.mk (Execution.resolvent (Q ∘ f) A .closed c) = C} →
    {c : Execution Q A .closed //
      Configuration.mk (Execution.resolvent Q A .closed c) = C} :=
  fun c => ⟨collapseClass f Q A c.1, (collapseClass_residual f Q A c.1).trans c.2⟩

/-- A residual-restricted fibre is the entire native collapse fibre:
the residual condition is automatic by preservation of configurations. -/
def collapseResidualFibreEquiv [DecidableEq Symbol] (f : ι → κ)
    (Q : κ → Clause Symbol) (A : Symbol → Prop) (C : Configuration Symbol)
    (c₀ : {c : Execution Q A .closed //
      Configuration.mk (Execution.resolvent Q A .closed c) = C}) :
    {c // collapseResidualClass f Q A C c = c₀} ≃
    {c : Execution (Q ∘ f) A .closed // collapseClass f Q A c = c₀.1} where
  toFun c := ⟨c.1.1, congrArg Subtype.val c.2⟩
  invFun c := ⟨⟨c.1, by
    rw [← collapseClass_residual f Q A c.1, c.2]
    exact c₀.2⟩, Subtype.ext c.2⟩
  left_inv c := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv c := by apply Subtype.ext; rfl

/-- **Global weighted source aggregation for exactly shared clause
representatives.** No finite support, finite weights, or surjectivity
assumption on the source map is needed. -/
theorem executeIndexed_aggregate [DecidableEq Symbol] (f : ι → κ)
    (Q : κ → Clause Symbol) (A : Symbol → Prop) (w : ι → ℝ≥0∞) :
    executeIndexed (Q ∘ f) w A = executeIndexed Q (aggregateWeights f w) A := by
  funext C
  unfold executeIndexed
  let q := collapseResidualClass f Q A C
  rw [← (Equiv.sigmaFiberEquiv q).tsum_eq
    (fun c => groupoidWeight w (Execution.rep (Q ∘ f) A .closed c.1)),
    ENNReal.tsum_sigma']
  refine tsum_congr fun c₀ => ?_
  calc
    _ = ∑' c : {c : Execution (Q ∘ f) A .closed // collapseClass f Q A c = c₀.1},
        groupoidWeight w (Execution.rep (Q ∘ f) A .closed c.1) :=
      (collapseResidualFibreEquiv f Q A C c₀).tsum_eq _
    _ = _ := tsum_collapseClass_aggregate f Q A w c₀.1

end SourceRefinement


section RepresentativeTransport

variable {ι : Type u} {Symbol : Type v} {P Q : ι → Clause Symbol} {A : Symbol → Prop}

/-- Moving occurrence positions transports finite instance automorphisms
without changing their underlying permutations. -/
def moveAut (π : ι → Nat → Nat) (δ : TranscendentalSyntax.Interaction ι)
    (h : ∀ o ∈ δ.endpoints, o.inst < δ.instances.length)
    (hδ : LinksAtInstances δ) (e : InstanceIso δ δ) :
    InstanceIso (δ.movePositions π) (δ.movePositions π) :=
  InstanceIso.ofIso ((e.toIso hδ hδ).movePositions π h h)

theorem moveAut_apply (π : ι → Nat → Nat) (δ : TranscendentalSyntax.Interaction ι)
    (h : ∀ o ∈ δ.endpoints, o.inst < δ.instances.length)
    (hδ : LinksAtInstances δ) (e : InstanceIso δ δ)
    (n : Fin δ.instances.length) :
    ((moveAut π δ h hδ e).toEquiv n : ℕ) = (e.toEquiv n : ℕ) := by
  change (e.toIso hδ hδ).toFun n = _
  exact e.toIso_toFun_of_lt hδ hδ n.2

theorem moveAut_injective (π : ι → Nat → Nat) (δ : TranscendentalSyntax.Interaction ι)
    (h : ∀ o ∈ δ.endpoints, o.inst < δ.instances.length)
    (hδ : LinksAtInstances δ) :
    Function.Injective (moveAut π δ h hδ) := by
  intro e d he
  apply InstanceIso.ext
  apply Equiv.ext
  intro n
  apply Fin.ext
  exact (moveAut_apply π δ h hδ e n).symm.trans
    ((congrArg (fun g : InstanceIso (δ.movePositions π) (δ.movePositions π) =>
      (g.toEquiv n : ℕ)) he).trans (moveAut_apply π δ h hδ d n))

/-- Position renaming preserves automorphism orders of admissible
interactions. Use injections in both directions, avoiding any choice
of values of a core isomorphism outside the finite instance set. -/
theorem autCard_movePositions (R : ∀ i, Clause.Renaming (P i) (Q i))
    {A : Symbol → Prop} {δ : TranscendentalSyntax.Interaction ι}
    (h : δ.Admissible P A) :
    InstanceIso.autCard (δ.movePositions (TranscendentalSyntax.Interaction.Renamings.pos R)) =
      InstanceIso.autCard δ := by
  let π := TranscendentalSyntax.Interaction.Renamings.pos R
  let π' := TranscendentalSyntax.Interaction.Renamings.pos fun i => (R i).symm
  have h' := TranscendentalSyntax.Interaction.admissible_movePositions R h
  have hf : InstanceIso.autCard δ ≤ InstanceIso.autCard (δ.movePositions π) :=
    Nat.card_le_card_of_injective _ (moveAut_injective π δ
      (fun _ => h.inst_lt_of_mem_endpoints) (linksAtInstances_of_admissible h))
  have hb : InstanceIso.autCard (δ.movePositions π) ≤
      InstanceIso.autCard ((δ.movePositions π).movePositions π') :=
    Nat.card_le_card_of_injective _ (moveAut_injective π' (δ.movePositions π)
      (fun _ => h'.inst_lt_of_mem_endpoints) (linksAtInstances_of_admissible h'))
  have he : (δ.movePositions π).movePositions π' = δ :=
    TranscendentalSyntax.Interaction.movePositions_symm_movePositions R δ
  rw [he] at hb
  exact le_antisymm hb hf

/-- The numerator is unchanged literally, and the denominator by
finite automorphism transport. -/
theorem groupoidWeight_movePositions (R : ∀ i, Clause.Renaming (P i) (Q i))
    {A : Symbol → Prop} {δ : TranscendentalSyntax.Interaction ι}
    (h : δ.Admissible P A) (w : ι → ℝ≥0∞) :
    groupoidWeight w (δ.movePositions (TranscendentalSyntax.Interaction.Renamings.pos R)) =
      groupoidWeight w δ := by
  unfold groupoidWeight
  rw [autCard_movePositions R h]
  rfl


/-- Native execution reads the groupoid weight of any accepted
representative, independently of the quotient representative choice. -/
theorem native_groupoidWeight_rep_mk (P : ι → Clause Symbol)
    (A : Symbol → Prop) (w : ι → ℝ≥0∞)
    (δ : TranscendentalSyntax.Interaction ι) (h : δ.Accepted P A .closed) :
    groupoidWeight w (Execution.rep P A .closed (Execution.mk P A .closed δ h)) =
      groupoidWeight w δ :=
  groupoidWeight_eq_of_isomorphic (linksAtInstances_of_admissible h.admissible)
    (linksAtInstances_of_admissible (Execution.rep_accepted P A .closed _).admissible)
    (Execution.isomorphic_rep P A .closed δ h)

/-- The native correspondence induced by renaming preserves the
groupoid weight of every accepted execution class. -/
theorem renaming_execution_weight [DecidableEq Symbol]
    (R : ∀ i, Clause.Renaming (P i) (Q i)) (A : Symbol → Prop)
    (w : ι → ℝ≥0∞) (c : Execution P A .closed) :
    groupoidWeight w (Execution.rep Q A .closed
      ((Execution.Correspondence.ofRenaming R A .closed).execution c)) =
      groupoidWeight w (Execution.rep P A .closed c) := by
  induction c using Quotient.inductionOn with
  | h δ =>
    change groupoidWeight w (Execution.rep Q A .closed
      ((Execution.Correspondence.ofRenaming R A .closed).execution
        (Execution.mk P A .closed δ.1 δ.2))) =
      groupoidWeight w (Execution.rep P A .closed (Execution.mk P A .closed δ.1 δ.2))
    rw [Execution.Correspondence.execution_mk, native_groupoidWeight_rep_mk,
      native_groupoidWeight_rep_mk]
    exact groupoidWeight_movePositions R δ.2.admissible w

/-- An execution correspondence is an equivalence of its native
execution classes. -/
def correspondenceEquiv [DecidableEq Symbol]
    (D : Execution.Correspondence P Q A .closed) :
    Execution P A .closed ≃ Execution Q A .closed where
  toFun := D.execution
  invFun := D.executionInv
  left_inv := D.executionInv_execution
  right_inv := D.execution_executionInv

/-- Restrict a native correspondence to a fixed exact residual
configuration, using the certified bridge for core variants. -/
def correspondenceResidualEquiv [DecidableEq Symbol]
    (D : Execution.Correspondence P Q A .closed) (C : Configuration Symbol) :
    {c : Execution P A .closed // Configuration.mk (Execution.resolvent P A .closed c) = C} ≃
    {c : Execution Q A .closed // Configuration.mk (Execution.resolvent Q A .closed c) = C} where
  toFun c := ⟨D.execution c.1,
    (configuration_eq_of_clauseVariant (D.resolvent_execution c.1)).trans c.2⟩
  invFun c := ⟨D.executionInv c.1,
    (configuration_eq_of_clauseVariant (D.resolvent_executionInv c.1)).trans c.2⟩
  left_inv c := Subtype.ext (D.executionInv_execution c.1)
  right_inv c := Subtype.ext (D.execution_executionInv c.1)

/-- Renaming the variables and positions in each source independently
does not change any coefficient of indexed execution. -/
theorem executeIndexed_renaming [DecidableEq Symbol]
    (R : ∀ i, Clause.Renaming (P i) (Q i)) (w : ι → ℝ≥0∞) (A : Symbol → Prop) :
    executeIndexed P w A = executeIndexed Q w A := by
  funext C
  unfold executeIndexed
  let D := Execution.Correspondence.ofRenaming R A .closed
  let e := correspondenceResidualEquiv D C
  calc
    _ = ∑' c : {c : Execution P A .closed //
        Configuration.mk (Execution.resolvent P A .closed c) = C},
        groupoidWeight w (Execution.rep Q A .closed (e c).1) := by
      apply tsum_congr
      intro c
      exact (renaming_execution_weight R A w c.1).symm
    _ = _ := e.tsum_eq (fun c : {c : Execution Q A .closed //
      Configuration.mk (Execution.resolvent Q A .closed c) = C} =>
      groupoidWeight w (Execution.rep Q A .closed c.1))

theorem executeIndexed_variant [DecidableEq Symbol]
    (h : ∀ i, Clause.Variant (P i) (Q i)) (w : ι → ℝ≥0∞) (A : Symbol → Prop) :
    executeIndexed P w A = executeIndexed Q w A :=
  executeIndexed_renaming (fun i => Classical.choice (h i).renaming) w A

end RepresentativeTransport

/-- **Presentation independence at one.** Every indexed presentation
executes exactly as its aggregated series of configurations. This
uses native full closure; neither finite support nor finite weights
are required. -/
theorem executeIndexed_present {ι : Type u} {Symbol : Type v}
    [DecidableEq Symbol] (P : ι → Clause Symbol) (w : ι → ℝ≥0∞)
    (A : Symbol → Prop) :
    executeIndexed P w A = execute (present P w) A := by
  let f : ι → Configuration Symbol := fun i => Configuration.mk (P i)
  have h : ∀ i, Clause.Variant (P i) ((representative ∘ f) i) := by
    intro i
    apply configuration_eq_iff_clauseVariant.1
    exact (mk_representative (f i)).symm
  calc
    _ = executeIndexed (representative ∘ f) w A := executeIndexed_variant h w A
    _ = executeIndexed representative (SourceRefinement.aggregateWeights f w) A :=
      SourceRefinement.executeIndexed_aggregate f representative A w
    _ = _ := rfl

/-- Any two indexed presentations of the same series yield the same
executed series, even with different source-index types. -/
theorem executeIndexed_eq_of_present_eq {ι : Type u} {κ : Type*} {Symbol : Type v}
    [DecidableEq Symbol] (P : ι → Clause Symbol) (Q : κ → Clause Symbol)
    (w : ι → ℝ≥0∞) (z : κ → ℝ≥0∞) (A : Symbol → Prop)
    (h : present P w = present Q z) :
    executeIndexed P w A = executeIndexed Q z A := by
  rw [executeIndexed_present, executeIndexed_present, h]

end SeriesAtOne

end Contraction
