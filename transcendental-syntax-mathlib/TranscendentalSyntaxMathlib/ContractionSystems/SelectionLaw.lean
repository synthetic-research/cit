import TranscendentalSyntaxMathlib.ContractionSystems.ClassSeries
import TranscendentalSyntaxMathlib.ContractionSystems.ContractionFlow

/-!
# The selection law

Paper II (Algebra) at main 0e8f3800, Section 5.2, in a linear contraction system (Definition 3.1,
ALG-013): Theorem 5.6, *The selection law* (ALG-340), and Corollary 5.10, *Two requirement sets*
(ALG-341).
-/

namespace Contraction

open Finset PowerSeries MultiplicityOperators

/-! ## Selections and their composite -/

/-- A **selection** `σ = (m, q)` (Definition 4.1, ALG-027): marks `m` on the complementary pairs
and a set `q` of *required* types. The marks are given on every set of at most two types; the
operators read them only on complementary pairs. -/
@[ext]
structure Selection (k Ty : Type*) where
  /-- The marks `m`. -/
  marks : Sym2 Ty → k
  /-- The required types `q`. -/
  required : Set Ty

namespace Selection

variable {k Ty : Type*} [AddMonoid k]

open Classical in
/-- The marks `[no type in q] m`: the marks of `m` on the pairs with no type in `q`, and `0` on
the others. -/
noncomputable def freeMarks (q : Set Ty) (m : Sym2 Ty → k) : Sym2 Ty → k :=
  fun e => if LinearContractionSystem.IsFree q e then m e else 0

theorem freeMarks_of_isFree {q : Set Ty} {m : Sym2 Ty → k} {e : Sym2 Ty}
    (h : LinearContractionSystem.IsFree q e) : freeMarks q m e = m e :=
  ite_eq_left h

theorem freeMarks_of_not_isFree {q : Set Ty} {m : Sym2 Ty → k} {e : Sym2 Ty}
    (h : ¬ LinearContractionSystem.IsFree q e) : freeMarks q m e = 0 :=
  ite_eq_right h

theorem isFree_of_freeMarks_ne_zero {q : Set Ty} {m : Sym2 Ty → k} {e : Sym2 Ty}
    (h : freeMarks q m e ≠ 0) : LinearContractionSystem.IsFree q e := by
  by_contra h'
  exact h (freeMarks_of_not_isFree h')

theorem isFree_union_iff {q q' : Set Ty} {e : Sym2 Ty} :
    LinearContractionSystem.IsFree (q ∪ q') e ↔
      LinearContractionSystem.IsFree q e ∧ LinearContractionSystem.IsFree q' e :=
  ⟨fun h => ⟨fun a ha haq => h a ha (Or.inl haq), fun a ha haq => h a ha (Or.inr haq)⟩,
    fun h a ha haq => haq.elim (h.1 a ha) (h.2 a ha)⟩

theorem isFree_empty (e : Sym2 Ty) : LinearContractionSystem.IsFree (∅ : Set Ty) e :=
  fun a _ => Set.notMem_empty a

theorem freeMarks_add (q : Set Ty) (m m' : Sym2 Ty → k) :
    freeMarks q (m + m') = freeMarks q m + freeMarks q m' := by
  funext e
  by_cases h : LinearContractionSystem.IsFree q e
  · rw [Pi.add_apply, freeMarks_of_isFree h, freeMarks_of_isFree h, freeMarks_of_isFree h,
      Pi.add_apply]
  · rw [Pi.add_apply, freeMarks_of_not_isFree h, freeMarks_of_not_isFree h,
      freeMarks_of_not_isFree h, add_zero]

theorem freeMarks_zero (q : Set Ty) : freeMarks q (0 : Sym2 Ty → k) = 0 := by
  funext e
  by_cases h : LinearContractionSystem.IsFree q e
  · rw [freeMarks_of_isFree h]
  · rw [freeMarks_of_not_isFree h, Pi.zero_apply]

theorem freeMarks_empty (m : Sym2 Ty → k) : freeMarks ∅ m = m :=
  funext fun e => freeMarks_of_isFree (isFree_empty e)

/-- `[no type in q] [no type in q'] = [no type in q ∪ q']`. -/
theorem freeMarks_freeMarks (q q' : Set Ty) (m : Sym2 Ty → k) :
    freeMarks q (freeMarks q' m) = freeMarks (q ∪ q') m := by
  funext e
  by_cases h : LinearContractionSystem.IsFree q e
  · by_cases h' : LinearContractionSystem.IsFree q' e
    · rw [freeMarks_of_isFree h, freeMarks_of_isFree h',
        freeMarks_of_isFree (isFree_union_iff.2 ⟨h, h'⟩)]
    · rw [freeMarks_of_isFree h, freeMarks_of_not_isFree h',
        freeMarks_of_not_isFree fun h'' => h' (isFree_union_iff.1 h'').2]
  · rw [freeMarks_of_not_isFree h, freeMarks_of_not_isFree fun h'' => h (isFree_union_iff.1 h'').1]

/-- **The monoid of selections** (Theorem 5.6(1), ALG-340, with Definition 5.4, ALG-045): the
composite `σ · σ' = (m + [no type in q] m', q ∪ q')`, first `σ` and then `σ'`, is associative,
with the unit `(0, ∅)`. Associativity rests on `freeMarks_freeMarks`. -/
noncomputable instance : Monoid (Selection k Ty) where
  mul σ σ' := ⟨σ.marks + freeMarks σ.required σ'.marks, σ.required ∪ σ'.required⟩
  one := ⟨0, ∅⟩
  mul_assoc σ σ' σ'' := by
    refine Selection.ext ?_ (Set.union_assoc _ _ _)
    show σ.marks + freeMarks σ.required σ'.marks + freeMarks (σ.required ∪ σ'.required) σ''.marks =
      σ.marks + freeMarks σ.required (σ'.marks + freeMarks σ'.required σ''.marks)
    rw [freeMarks_add, freeMarks_freeMarks, add_assoc]
  one_mul σ := by
    refine Selection.ext ?_ (Set.empty_union _)
    show 0 + freeMarks ∅ σ.marks = σ.marks
    rw [freeMarks_empty, zero_add]
  mul_one σ := by
    refine Selection.ext ?_ (Set.union_empty _)
    show σ.marks + freeMarks σ.required 0 = σ.marks
    rw [freeMarks_zero, add_zero]

theorem mul_marks (σ σ' : Selection k Ty) :
    (σ * σ').marks = σ.marks + freeMarks σ.required σ'.marks :=
  rfl

theorem mul_required (σ σ' : Selection k Ty) :
    (σ * σ').required = σ.required ∪ σ'.required :=
  rfl

theorem one_marks : (1 : Selection k Ty).marks = 0 :=
  rfl

theorem one_required : (1 : Selection k Ty).required = ∅ :=
  rfl

end Selection

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## The requirement projection of a set of types -/

/-- No type of `C` lies in `q`. -/
def TypesOutside (q : Set Ty) (C : Conf) : Prop := ∀ p ∈ K.positions C, K.typ C p ∉ q

open Classical in
/-- The requirement projection `cp_q` of a set of types `q` (Definition 3.7, ALG-015): it keeps
the configurations with no type in `q` and sends the others to `0`. -/
noncomputable def projectTypes (q : Set Ty) : Module.End k (Conf →₀ k) :=
  Finsupp.linearCombination k fun C => if K.TypesOutside q C then Finsupp.single C 1 else 0

open Classical in
theorem projectTypes_single (q : Set Ty) (C : Conf) :
    K.projectTypes q (Finsupp.single C 1) =
      if K.TypesOutside q C then Finsupp.single C 1 else 0 := by
  simp [projectTypes, Finsupp.linearCombination_single]

theorem projectTypes_single_of_outside {q : Set Ty} {C : Conf} (h : K.TypesOutside q C) :
    K.projectTypes q (Finsupp.single C 1) = Finsupp.single C 1 := by
  classical
  rw [projectTypes_single]
  simp [h]

theorem projectTypes_single_of_not_outside {q : Set Ty} {C : Conf} (h : ¬ K.TypesOutside q C) :
    K.projectTypes q (Finsupp.single C 1) = 0 := by
  classical
  rw [projectTypes_single]
  simp [h]

theorem projectTypes_eq_self {q : Set Ty} {w : Conf →₀ k}
    (h : ∀ D ∈ w.support, K.TypesOutside q D) : K.projectTypes q w = w := by
  rw [linearMap_apply_eq_sum]
  conv_rhs => rw [← Finsupp.sum_single w]
  exact Finsupp.sum_congr fun D hD => by
    rw [K.projectTypes_single_of_outside (h D hD), Finsupp.smul_single_one]

theorem projectTypes_eq_zero {q : Set Ty} {w : Conf →₀ k}
    (h : ∀ D ∈ w.support, ¬ K.TypesOutside q D) : K.projectTypes q w = 0 := by
  rw [linearMap_apply_eq_sum]
  exact Finset.sum_eq_zero fun D hD => by
    dsimp only
    rw [K.projectTypes_single_of_not_outside (h D hD), smul_zero]

theorem typesOutside_of_positions_eq_empty {C : Conf} (h : K.positions C = ∅) (q : Set Ty) :
    K.TypesOutside q C := fun p hp => absurd (h ▸ hp) (notMem_empty p)

theorem typesOutside_union_iff {q q' : Set Ty} {C : Conf} :
    K.TypesOutside (q ∪ q') C ↔ K.TypesOutside q C ∧ K.TypesOutside q' C :=
  ⟨fun h => ⟨fun p hp hq => h p hp (Or.inl hq), fun p hp hq => h p hp (Or.inr hq)⟩,
    fun h p hp hq => hq.elim (h.1 p hp) (h.2 p hp)⟩

/-- `cp_{q'} cp_q = cp_{q ∪ q'}`, with no axiom. -/
theorem projectTypes_mul_projectTypes (q q' : Set Ty) :
    K.projectTypes q' * K.projectTypes q = K.projectTypes (q ∪ q') := by
  refine linearMap_ext_single fun C => ?_
  rw [mul_apply_eq_comp]
  by_cases hq : K.TypesOutside q C
  · rw [K.projectTypes_single_of_outside hq]
    by_cases hq' : K.TypesOutside q' C
    · rw [K.projectTypes_single_of_outside hq',
        K.projectTypes_single_of_outside (K.typesOutside_union_iff.2 ⟨hq, hq'⟩)]
    · rw [K.projectTypes_single_of_not_outside hq',
        K.projectTypes_single_of_not_outside fun h => hq' (K.typesOutside_union_iff.1 h).2]
  · rw [K.projectTypes_single_of_not_outside hq, map_zero,
      K.projectTypes_single_of_not_outside fun h => hq (K.typesOutside_union_iff.1 h).1]

/-- `cp_∅ = id`. -/
theorem projectTypes_empty : K.projectTypes (∅ : Set Ty) = 1 :=
  linearMap_ext_single fun C => by
    rw [K.projectTypes_single_of_outside fun p _ => Set.notMem_empty (K.typ C p)]
    rfl

theorem kept_iff_typesOutside {R : Set Ty} {B : Set Sym} {C : Conf} :
    K.Kept R B C ↔ K.TypesOutside (R ∩ K.typesOn B) C :=
  Iff.rfl

/-- `cp_{B,R} = cp_{R ∩ 𝕋_B}` (Definition 3.7, ALG-015). -/
theorem project_eq_projectTypes (R : Set Ty) (B : Set Sym) :
    K.project R B = K.projectTypes (R ∩ K.typesOn B) := by
  refine linearMap_ext_single fun C => ?_
  by_cases h : K.Kept R B C
  · rw [K.project_single_of_kept h,
      K.projectTypes_single_of_outside (K.kept_iff_typesOutside.1 h)]
  · rw [K.project_single_of_not_kept h,
      K.projectTypes_single_of_not_outside fun h' => h (K.kept_iff_typesOutside.2 h')]

theorem typesOutside_smul_iff {q : Set Ty} (π : Equiv.Perm Pos) (C : Conf) :
    K.TypesOutside q (π • C) ↔ K.TypesOutside q C := by
  constructor
  · intro h p hp hq
    apply h (π p) (K.mem_positions_smul.2 hp)
    rwa [K.typ_smul]
  · intro h p hp hq
    have hp' : π (π.symm p) ∈ K.positions (π • C) := by rwa [Equiv.apply_symm_apply]
    apply h (π.symm p) (K.mem_positions_smul.1 hp')
    rw [← K.typ_smul π C (π.symm p), Equiv.apply_symm_apply]
    exact hq

/-- Every `cp_q` commutes with transport, since transport keeps types. No axiom is used. -/
theorem projectTypes_equivariant (q : Set Ty) :
    Equivariant (Equiv.Perm Pos) (K.projectTypes q) := by
  intro π
  refine linearMap_ext_single fun C => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, transport_single]
  by_cases h : K.TypesOutside q C
  · rw [K.projectTypes_single_of_outside ((K.typesOutside_smul_iff π C).2 h),
      K.projectTypes_single_of_outside h, transport_single]
  · rw [K.projectTypes_single_of_not_outside fun h' => h ((K.typesOutside_smul_iff π C).1 h'),
      K.projectTypes_single_of_not_outside h, map_zero]

theorem typesOutside_of_mem_support (h1 : K.TypesKept) {q : Set Ty} {C D : Conf} {P : Sym2 Pos}
    (hP : K.IsPair C P) (hD : D ∈ (K.contract C {P}).support) (hC : K.TypesOutside q C) :
    K.TypesOutside q D := by
  intro p hpD hq
  have hpos := K.positions_of_mem_support hP hD
  have hpC : p ∈ K.positions C := (mem_sdiff.1 (hpos ▸ hpD)).1
  apply hC p hpC
  rw [← h1 (K.isMatching_singleton hP) D hD p hpD]
  exact hq

theorem not_typesOutside_of_mem_support (h1 : K.TypesKept) {q : Set Ty} {C D : Conf}
    {P : Sym2 Pos} (hP : K.IsPair C P) (hD : D ∈ (K.contract C {P}).support) {p : Pos}
    (hp : p ∈ K.positions C) (hpP : p ∉ P) (hq : K.typ C p ∈ q) : ¬ K.TypesOutside q D := by
  have hpD : p ∈ K.positions D := by
    rw [K.positions_of_mem_support hP hD]
    exact mem_sdiff.2 ⟨hp, fun h => hpP (Sym2.mem_toFinset.1 h)⟩
  intro hout
  apply hout p hpD
  rw [h1 (K.isMatching_singleton hP) D hD p hpD]
  exact hq

/-- **Lemma 5.5(2)** (ALG-046) for every set of types `q`: in a linear contraction system that
satisfies (C1), `cp_q D_m = D_m cp_q` if no complementary pair with a nonzero mark has a type in
`q`. -/
theorem projectTypes_weighted_comm (h1 : K.TypesKept) {q : Set Ty} {c : Sym2 Ty → k}
    (hc : ∀ e, c e ≠ 0 → IsFree q e) : Commute (K.projectTypes q) (K.weighted c) := by
  refine linearMap_ext_single fun C => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  by_cases hC : K.TypesOutside q C
  · rw [K.projectTypes_single_of_outside hC, weighted_single, map_sum]
    refine sum_congr rfl fun P hP => ?_
    rw [map_smul, K.projectTypes_eq_self fun D hD =>
      K.typesOutside_of_mem_support h1 ((K.mem_pairs).1 hP) hD hC]
  · rw [K.projectTypes_single_of_not_outside hC, map_zero, weighted_single, map_sum]
    refine sum_eq_zero fun P hP => ?_
    have hP' := (K.mem_pairs).1 hP
    by_cases hcP : c (K.edge C P) = 0
    · rw [hcP, zero_smul, map_zero]
    · simp only [TypesOutside, not_forall, not_not] at hC
      obtain ⟨p, hp, hq⟩ := hC
      have hpP : p ∉ P := fun hpP =>
        hc _ hcP (K.typ C p) ((K.edge_mem_iff).2 ⟨p, hpP, rfl⟩) hq
      rw [map_smul, K.projectTypes_eq_zero fun D hD =>
        K.not_typesOutside_of_mem_support h1 hP' hD hp hpP hq, smul_zero]

/-- On the image of `cp_q`, `D_{m'} = D_{[no type in q] m'}`: a configuration with no type in `q`
has no pair with a type in `q`. No axiom is used. -/
theorem weighted_mul_projectTypes (q : Set Ty) (c : Sym2 Ty → k) :
    K.weighted c * K.projectTypes q = K.weighted (Selection.freeMarks q c) * K.projectTypes q := by
  refine linearMap_ext_single fun C => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  by_cases hC : K.TypesOutside q C
  · rw [K.projectTypes_single_of_outside hC, weighted_single, weighted_single]
    refine sum_congr rfl fun P hP => ?_
    have hfree : IsFree q (K.edge C P) := by
      intro a ha haq
      obtain ⟨p, hp, rfl⟩ := (K.edge_mem_iff).1 ha
      exact hC p (((K.mem_pairs).1 hP).2.1 p hp) haq
    rw [Selection.freeMarks_of_isFree hfree]
  · rw [K.projectTypes_single_of_not_outside hC, map_zero, map_zero]

/-! ## The expectation of a selection -/

/-- The expectation `E_σ = cp_q e^{D_m}` of a selection `σ = (m, q)` (Definition 4.1, ALG-027),
on formal combinations of configurations. -/
noncomputable def selectionExpectation (σ : Selection k Ty) : Module.End k (Conf →₀ k) :=
  K.projectTypes σ.required * locExp (K.weighted σ.marks)

/-- **The core of the proof of Theorem 5.6(1)** (ALG-340): if `D_{m̃}` commutes with `D_m` and with
`cp_q`, where `m̃ = [no type in q] m'`, then `E_{σ'} E_σ = E_{σ·σ'}`. -/
theorem selectionExpectation_mul_of [CharZero k] {σ σ' : Selection k Ty}
    (hD : Commute (K.weighted (Selection.freeMarks σ.required σ'.marks)) (K.weighted σ.marks))
    (hp : Commute (K.weighted (Selection.freeMarks σ.required σ'.marks))
      (K.projectTypes σ.required)) :
    K.selectionExpectation σ' * K.selectionExpectation σ = K.selectionExpectation (σ * σ') := by
  rw [selectionExpectation, selectionExpectation, selectionExpectation,
    mul_locExp_mul_mul_locExp (K.locallyNilpotent_weighted _) (K.locallyNilpotent_weighted _)
      (K.locallyNilpotent_weighted _) (K.weighted_mul_projectTypes _ _) hp hD,
    projectTypes_mul_projectTypes, ← weighted_add, add_comm]
  rfl

/-- **Theorem 5.6(1)** (ALG-340) on formal combinations of configurations: under (C1) and (C4),
`E_{σ'} E_σ = E_{σ·σ'}`. -/
theorem selectionExpectation_mul [CharZero k] (h1 : K.TypesKept) (h4 : K.Staged)
    (σ σ' : Selection k Ty) :
    K.selectionExpectation σ' * K.selectionExpectation σ = K.selectionExpectation (σ * σ') :=
  K.selectionExpectation_mul_of (K.weighted_comm h1 h4 _ _)
    (K.projectTypes_weighted_comm h1 fun _ he => Selection.isFree_of_freeMarks_ne_zero he).symm

/-- `E_{(0,∅)} = id`, with no axiom. -/
theorem selectionExpectation_one : K.selectionExpectation (1 : Selection k Ty) = 1 := by
  rw [selectionExpectation, Selection.one_marks, Selection.one_required, weighted_zero,
    locExp_zero, projectTypes_empty, one_mul]

/-- Under (C2), every `E_σ` commutes with transport. -/
theorem selectionExpectation_equivariant (h2 : K.Natural) (σ : Selection k Ty) :
    Equivariant (Equiv.Perm Pos) (K.selectionExpectation σ) :=
  (K.projectTypes_equivariant _).mul
    (equivariant_locExp (K.weighted_equivariant h2 _) (K.locallyNilpotent_weighted _))

/-- `E_σ` on the formal combinations of classes of configurations, induced by (C2). -/
noncomputable def classSelectionExpectation (σ : Selection k Ty) :
    Module.End k (Orbits (Equiv.Perm Pos) Conf →₀ k) :=
  descend (Equiv.Perm Pos) (K.selectionExpectation σ)

theorem classSelectionExpectation_single_mk (h2 : K.Natural) (σ : Selection k Ty) (C : Conf) :
    K.classSelectionExpectation σ (Finsupp.single (Quotient.mk'' C) 1) =
      toOrbits (K.selectionExpectation σ (Finsupp.single C 1)) := by
  rw [← toOrbits_single, classSelectionExpectation,
    descend_toOrbits (K.selectionExpectation_equivariant h2 σ)]

/-- Under (C2), `E_σ` on the classes is `cp_q e^{D_m}` for the induced operators. -/
theorem classSelectionExpectation_eq (h2 : K.Natural) (σ : Selection k Ty) :
    K.classSelectionExpectation σ = descend (Equiv.Perm Pos) (K.projectTypes σ.required) *
      locExp (descend (Equiv.Perm Pos) (K.weighted σ.marks)) := by
  rw [classSelectionExpectation, selectionExpectation,
    descend_mul (K.projectTypes_equivariant _)
      (equivariant_locExp (K.weighted_equivariant h2 _) (K.locallyNilpotent_weighted _)),
    descend_locExp (K.weighted_equivariant h2 _) (K.locallyNilpotent_weighted _)]

theorem classSelectionExpectation_mul [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (σ σ' : Selection k Ty) :
    K.classSelectionExpectation σ' * K.classSelectionExpectation σ =
      K.classSelectionExpectation (σ * σ') := by
  rw [classSelectionExpectation, classSelectionExpectation, classSelectionExpectation,
    ← descend_mul (K.selectionExpectation_equivariant h2 σ')
      (K.selectionExpectation_equivariant h2 σ), K.selectionExpectation_mul h1 h4]

theorem classSelectionExpectation_one : K.classSelectionExpectation (1 : Selection k Ty) = 1 := by
  rw [classSelectionExpectation, selectionExpectation_one, descend_one]

/-- `E_σ` on the configuration algebra `Λ(𝕂)`. -/
noncomputable def algebraSelectionExpectation (σ : Selection k Ty) :
    Module.End k K.ClassAlgebra :=
  K.toAlgebraEnd (K.classSelectionExpectation σ)

/-- **Theorem 5.6(1)** (ALG-340) on `Λ(𝕂)`: under (C1), (C2) and (C4), `E_{σ'} E_σ = E_{σ·σ'}`. -/
theorem algebraSelectionExpectation_mul [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (σ σ' : Selection k Ty) :
    K.algebraSelectionExpectation σ' * K.algebraSelectionExpectation σ =
      K.algebraSelectionExpectation (σ * σ') := by
  rw [algebraSelectionExpectation, algebraSelectionExpectation, algebraSelectionExpectation,
    ← toAlgebraEnd_mul, K.classSelectionExpectation_mul h1 h2 h4]

/-- **Theorem 5.6(1)** (ALG-340) on `Λ(𝕂)`: `E_{(0,∅)} = id`, with no axiom. -/
theorem algebraSelectionExpectation_one :
    K.algebraSelectionExpectation (1 : Selection k Ty) = 1 := by
  rw [algebraSelectionExpectation, classSelectionExpectation_one, toAlgebraEnd_one]

/-! ## Restriction to a set of types -/

/-- A *complementary pair* (Definition 3.7, ALG-015): a set `{a, b}` of complementary types,
possibly equal. -/
def IsComplementaryPair (e : Sym2 Ty) : Prop := ∃ a b, K.Compl a b ∧ e = s(a, b)

open Classical in
/-- The restriction `σ|_L` of a selection to a set of types `L` (Definition 5.4, ALG-045): it keeps
the marks of the complementary pairs with both types in `L`, and the required types in `L`. The
marks of the other pairs are `0`. -/
noncomputable def restriction (L : Set Ty) (σ : Selection k Ty) : Selection k Ty where
  marks e := if K.IsComplementaryPair e ∧ ∀ a ∈ e, a ∈ L then σ.marks e else 0
  required := σ.required ∩ L

theorem restriction_marks_mk {L : Set Ty} (σ : Selection k Ty) {a b : Ty} (hab : K.Compl a b)
    (ha : a ∈ L) (hb : b ∈ L) : (K.restriction L σ).marks s(a, b) = σ.marks s(a, b) :=
  ite_eq_left ⟨⟨a, b, hab, rfl⟩, fun x hx => by
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption⟩

theorem restriction_marks_of_not {L : Set Ty} (σ : Selection k Ty) {e : Sym2 Ty}
    (he : ¬ (K.IsComplementaryPair e ∧ ∀ a ∈ e, a ∈ L)) : (K.restriction L σ).marks e = 0 :=
  ite_eq_right he

theorem restriction_required (L : Set Ty) (σ : Selection k Ty) :
    (K.restriction L σ).required = σ.required ∩ L :=
  rfl

/-- `σ|_L = σ'|_L` exactly when the marks agree on the complementary pairs with both types in `L`
and the required types agree in `L`. -/
theorem restriction_eq_restriction_iff {L : Set Ty} {σ σ' : Selection k Ty} :
    K.restriction L σ = K.restriction L σ' ↔
      (∀ ⦃a b : Ty⦄, a ∈ L → b ∈ L → K.Compl a b → σ.marks s(a, b) = σ'.marks s(a, b)) ∧
        ∀ a ∈ L, (a ∈ σ.required ↔ a ∈ σ'.required) := by
  constructor
  · intro h
    refine ⟨fun a b ha hb hab => ?_, fun a ha => ?_⟩
    · rw [← K.restriction_marks_mk σ hab ha hb, ← K.restriction_marks_mk σ' hab ha hb, h]
    · have hr := Set.ext_iff.1 (congrArg Selection.required h) a
      rw [restriction_required, restriction_required] at hr
      exact ⟨fun hσ => (hr.1 ⟨hσ, ha⟩).1, fun hσ => (hr.2 ⟨hσ, ha⟩).1⟩
  · rintro ⟨hm, hr⟩
    refine Selection.ext (funext fun e => ?_) (Set.ext fun a => ?_)
    · by_cases he : K.IsComplementaryPair e ∧ ∀ a ∈ e, a ∈ L
      · obtain ⟨⟨a, b, hab, rfl⟩, hL⟩ := he
        have ha := hL a (Sym2.mem_mk_left a b)
        have hb := hL b (Sym2.mem_mk_right a b)
        rw [K.restriction_marks_mk σ hab ha hb, K.restriction_marks_mk σ' hab ha hb]
        exact hm ha hb hab
      · rw [K.restriction_marks_of_not σ he, K.restriction_marks_of_not σ' he]
    · rw [restriction_required, restriction_required, Set.mem_inter_iff, Set.mem_inter_iff]
      exact ⟨fun h => ⟨(hr a h.2).1 h.1, h.2⟩, fun h => ⟨(hr a h.2).2 h.1, h.2⟩⟩

/-! ## Theorem 5.6(3): restriction -/

theorem projectTypes_mem_supported_of {S : Conf → Prop} (q : Set Ty) {w : Conf →₀ k}
    (hw : w ∈ Finsupp.supported k k {D | S D}) :
    K.projectTypes q w ∈ Finsupp.supported k k {D | S D} := by
  rw [linearMap_apply_eq_sum, Finsupp.sum]
  refine Submodule.sum_mem _ fun D hD => Submodule.smul_mem _ _ ?_
  by_cases h : K.TypesOutside q D
  · rw [K.projectTypes_single_of_outside h]
    exact Finsupp.single_mem_supported k 1 (hw hD)
  · rw [K.projectTypes_single_of_not_outside h]
    exact Submodule.zero_mem _

/-- Under (C1), `E_σ` maps the combinations of configurations with types in `L` into themselves. -/
theorem selectionExpectation_mem_supported_typesIn (h1 : K.TypesKept) (σ : Selection k Ty)
    {L : Set Ty} {w : Conf →₀ k} (hw : w ∈ Finsupp.supported k k {D | K.TypesIn L D}) :
    K.selectionExpectation σ w ∈ Finsupp.supported k k {D | K.TypesIn L D} := by
  rw [selectionExpectation, mul_apply_eq_comp]
  exact K.projectTypes_mem_supported_of _ (K.locExp_weighted_mem_supported h1 _ hw)

theorem classSelectionExpectation_mem_supported_typesIn (h1 : K.TypesKept) (σ : Selection k Ty)
    {L : Set Ty} {g : Orbits (Equiv.Perm Pos) Conf →₀ k}
    (hg : g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out}) :
    K.classSelectionExpectation σ g ∈
      Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out} := by
  rw [classSelectionExpectation, descend, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun c hc => Submodule.smul_mem _ _ ?_
  exact toOrbits_mem_supported (fun π C => K.typesIn_smul_iff π C)
    (K.selectionExpectation_mem_supported_typesIn h1 σ (Finsupp.single_mem_supported k 1 (hg hc)))

/-- **Theorem 5.6(3)** (ALG-340) on `Λ(𝕂)`, first claim: under (C1), `E_σ` maps `Λ_L` into
itself. -/
theorem algebraSelectionExpectation_mem_typedAlgebra (h1 : K.TypesKept) (σ : Selection k Ty)
    {L : Set Ty} {x : K.ClassAlgebra} (hx : x ∈ K.typedAlgebra L) :
    K.algebraSelectionExpectation σ x ∈ K.typedAlgebra L :=
  K.toAlgebraEnd_mem_supportedAlgebra
    (fun _ hg => K.classSelectionExpectation_mem_supported_typesIn h1 σ hg) hx

theorem marks_edge_eq_of_restriction_eq {L : Set Ty} {σ σ' : Selection k Ty}
    (h : K.restriction L σ = K.restriction L σ') {C : Conf} (hC : K.TypesIn L C) {P : Sym2 Pos}
    (hP : P ∈ K.pairs C) : σ.marks (K.edge C P) = σ'.marks (K.edge C P) := by
  have hP' := (K.mem_pairs).1 hP
  induction P using Sym2.ind with
  | mk p q =>
    have hpq : p ≠ q := fun h' => hP'.1 (by rw [h', Sym2.mk_isDiag_iff])
    have hc := hP'.2.2 p (Sym2.mem_mk_left p q) q (Sym2.mem_mk_right p q) hpq
    exact (K.restriction_eq_restriction_iff.1 h).1 (hC p (hP'.2.1 p (Sym2.mem_mk_left p q)))
      (hC q (hP'.2.1 q (Sym2.mem_mk_right p q))) hc

theorem projectTypes_eq_of_mem_supported {L q q' : Set Ty} (h : ∀ a ∈ L, (a ∈ q ↔ a ∈ q'))
    {w : Conf →₀ k} (hw : w ∈ Finsupp.supported k k {D | K.TypesIn L D}) :
    K.projectTypes q w = K.projectTypes q' w := by
  rw [linearMap_apply_eq_sum (K.projectTypes q), linearMap_apply_eq_sum (K.projectTypes q')]
  refine Finsupp.sum_congr fun D hD => ?_
  have hL : K.TypesIn L D := hw hD
  have hiff : K.TypesOutside q D ↔ K.TypesOutside q' D :=
    ⟨fun h' p hp hq => h' p hp ((h _ (hL p hp)).2 hq),
      fun h' p hp hq => h' p hp ((h _ (hL p hp)).1 hq)⟩
  by_cases hk : K.TypesOutside q D
  · rw [K.projectTypes_single_of_outside hk, K.projectTypes_single_of_outside (hiff.1 hk)]
  · rw [K.projectTypes_single_of_not_outside hk,
      K.projectTypes_single_of_not_outside fun h' => hk (hiff.2 h')]

/-- Under (C1), `E_σ` depends on the combinations of configurations with types in `L` only on
`σ|_L`. -/
theorem selectionExpectation_eq_of_restriction_eq (h1 : K.TypesKept) {L : Set Ty}
    {σ σ' : Selection k Ty} (h : K.restriction L σ = K.restriction L σ') {w : Conf →₀ k}
    (hw : w ∈ Finsupp.supported k k {D | K.TypesIn L D}) :
    K.selectionExpectation σ w = K.selectionExpectation σ' w := by
  rw [selectionExpectation, selectionExpectation, mul_apply_eq_comp, mul_apply_eq_comp,
    locExp_apply_congr (K.locallyNilpotent_weighted _) (K.locallyNilpotent_weighted _)
      fun n => K.weighted_pow_eq_of_mem_supported h1
        (fun C hC P hP => K.marks_edge_eq_of_restriction_eq h hC hP) n hw]
  exact K.projectTypes_eq_of_mem_supported (K.restriction_eq_restriction_iff.1 h).2
    (K.locExp_weighted_mem_supported h1 _ hw)

theorem classSelectionExpectation_eq_of_restriction_eq (h1 : K.TypesKept) {L : Set Ty}
    {σ σ' : Selection k Ty} (h : K.restriction L σ = K.restriction L σ')
    {g : Orbits (Equiv.Perm Pos) Conf →₀ k}
    (hg : g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out}) :
    K.classSelectionExpectation σ g = K.classSelectionExpectation σ' g := by
  rw [classSelectionExpectation, classSelectionExpectation, descend, descend,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun c hc => ?_
  rw [K.selectionExpectation_eq_of_restriction_eq h1 h (Finsupp.single_mem_supported k 1 (hg hc))]

/-- **Theorem 5.6(3)** (ALG-340) on `Λ(𝕂)`, second claim: under (C1), `E_σ` depends on `Λ_L` only
on `σ|_L`. -/
theorem algebraSelectionExpectation_eq_of_restriction_eq (h1 : K.TypesKept) {L : Set Ty}
    {σ σ' : Selection k Ty} (h : K.restriction L σ = K.restriction L σ') {x : K.ClassAlgebra}
    (hx : x ∈ K.typedAlgebra L) :
    K.algebraSelectionExpectation σ x = K.algebraSelectionExpectation σ' x :=
  K.toAlgebraEnd_eq_iff.2 (fun _ hg => K.classSelectionExpectation_eq_of_restriction_eq h1 h hg)
    x hx

/-- On a configuration on at most one position, `E_σ` is `cp_q`. -/
theorem selectionExpectation_single_of_card_le_one {C : Conf} (h : (K.positions C).card ≤ 1)
    (σ : Selection k Ty) :
    K.selectionExpectation σ (Finsupp.single C 1) =
      K.projectTypes σ.required (Finsupp.single C 1) := by
  rw [selectionExpectation, mul_apply_eq_comp,
    locExp_apply_of_apply_eq_zero (K.locallyNilpotent_weighted _) (K.weighted_single_eq_zero h _)]

/-- On a configuration `C` on two positions `p` and `q` of complementary types,
`E_σ C = cp_q C + m{typ p, typ q} C/{p,q}`: a configuration on no position has no type to
require. -/
theorem selectionExpectation_single_of_pair {C : Conf} {p q : Pos} (hpq : p ≠ q)
    (hC : K.positions C = {p, q}) (hc : K.Compl (K.typ C p) (K.typ C q)) (σ : Selection k Ty) :
    K.selectionExpectation σ (Finsupp.single C 1) =
      K.projectTypes σ.required (Finsupp.single C 1) +
        σ.marks s(K.typ C p, K.typ C q) • K.contract C {s(p, q)} := by
  have hpairs := K.pairs_eq_singleton hpq hC hc
  have hD : ∀ D ∈ (K.contract C {s(p, q)}).support, K.positions D = ∅ := fun D hD =>
    K.positions_eq_empty_of_two_positions hpq hC hc hD
  have h1st : K.weighted σ.marks (Finsupp.single C 1) =
      σ.marks s(K.typ C p, K.typ C q) • K.contract C {s(p, q)} := by
    rw [weighted_single, hpairs, sum_singleton]
    rfl
  have h2nd : K.weighted σ.marks (K.contract C {s(p, q)}) = 0 := by
    rw [linearMap_apply_eq_sum]
    refine sum_eq_zero fun D hD' => ?_
    dsimp only
    rw [K.weighted_single_eq_zero (by rw [hD D hD', card_empty]; omega), smul_zero]
  have hsq : (K.weighted σ.marks ^ 2) (Finsupp.single C 1) = 0 := by
    rw [pow_two, mul_apply_eq_comp, h1st, map_smul, h2nd, smul_zero]
  rw [selectionExpectation, mul_apply_eq_comp, locExp_apply (K.locallyNilpotent_weighted _) hsq]
  simp only [expSum, sum_range_succ, sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, one_apply_eq_self]
  rw [h1st, map_add, map_smul, K.projectTypes_eq_self fun D hD' =>
    K.typesOutside_of_positions_eq_empty (hD D hD') _]

/-- **Theorem 5.6(3), necessity** (ALG-340), on the classes: in a linear contraction system that
satisfies (C2) and (R), if `E_σ = E_{σ'}` on `Λ_L`, then `σ|_L = σ'|_L`. Configurations on one
position give the required types in `L`, and configurations on two positions with a nonzero
contraction give the marks. -/
theorem restriction_eq_of_classSelectionExpectation_eq (h2 : K.Natural) (hR : K.Realised)
    {L : Set Ty} {σ σ' : Selection k Ty}
    (h : ∀ g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out},
      K.classSelectionExpectation σ g = K.classSelectionExpectation σ' g) :
    K.restriction L σ = K.restriction L σ' := by
  classical
  have hreq : ∀ a ∈ L, (a ∈ σ.required ↔ a ∈ σ'.required) := by
    intro a ha
    obtain ⟨C, p, hC, rfl⟩ := hR.1 a
    have htypes : K.TypesIn L C := by
      intro x hx
      rw [hC, mem_singleton] at hx
      rw [hx]
      exact ha
    have hmem := Finsupp.single_mem_supported k (1 : k)
      (s := {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out}) (a := Quotient.mk'' C)
      ((out_mk_iff (fun π C => K.typesIn_smul_iff π C) C).2 htypes)
    have hcard : (K.positions C).card ≤ 1 := by rw [hC, card_singleton]
    have hout : ∀ q : Set Ty, K.TypesOutside q C ↔ K.typ C p ∉ q := by
      intro q
      constructor
      · intro h'
        exact h' p (by rw [hC]; exact mem_singleton_self p)
      · intro h' x hx
        rw [hC, mem_singleton] at hx
        rw [hx]
        exact h'
    have hval : ∀ τ : Selection k Ty, K.classSelectionExpectation τ
        (Finsupp.single (Quotient.mk'' C) 1) =
          if K.typ C p ∈ τ.required then 0 else Finsupp.single (Quotient.mk'' C) 1 := by
      intro τ
      rw [K.classSelectionExpectation_single_mk h2,
        K.selectionExpectation_single_of_card_le_one hcard]
      by_cases hτ : K.typ C p ∈ τ.required
      · rw [ite_eq_left hτ, K.projectTypes_single_of_not_outside fun h' => (hout _).1 h' hτ,
          map_zero]
      · rw [ite_eq_right hτ, K.projectTypes_single_of_outside ((hout _).2 hτ), toOrbits_single]
    have heq := h _ hmem
    rw [hval, hval] at heq
    have hne : Finsupp.single (Quotient.mk'' C : Orbits (Equiv.Perm Pos) Conf) (1 : k) ≠ 0 :=
      Finsupp.single_ne_zero.2 one_ne_zero
    by_cases hm : K.typ C p ∈ σ.required <;> by_cases hm' : K.typ C p ∈ σ'.required
    · exact iff_of_true hm hm'
    · rw [ite_eq_left hm, ite_eq_right hm'] at heq
      exact absurd heq.symm hne
    · rw [ite_eq_right hm, ite_eq_left hm'] at heq
      exact absurd heq hne
    · exact iff_of_false hm hm'
  refine K.restriction_eq_restriction_iff.2 ⟨fun a b ha hb hab => ?_, hreq⟩
  obtain ⟨C, p, q, hpq, hC, rfl, rfl, hne⟩ := hR.2 hab
  have htypes : K.TypesIn L C := by
    intro x hx
    rw [hC, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hmem := Finsupp.single_mem_supported k (1 : k)
    (s := {c : Orbits (Equiv.Perm Pos) Conf | K.TypesIn L c.out}) (a := Quotient.mk'' C)
    ((out_mk_iff (fun π C => K.typesIn_smul_iff π C) C).2 htypes)
  have heq := h _ hmem
  rw [K.classSelectionExpectation_single_mk h2, K.classSelectionExpectation_single_mk h2,
    K.selectionExpectation_single_of_pair hpq hC hab,
    K.selectionExpectation_single_of_pair hpq hC hab,
    K.projectTypes_eq_of_mem_supported hreq (Finsupp.single_mem_supported k 1 htypes),
    map_add, map_add, map_smul, map_smul, add_right_inj, ← sub_eq_zero, ← sub_smul,
    smul_eq_zero] at heq
  rcases heq with heq | heq
  · exact sub_eq_zero.1 heq
  · exact absurd heq
      (K.toOrbits_ne_zero hne fun D hD => K.positions_eq_empty_of_two_positions hpq hC hab hD)

/-! ## The selections of sets of symbols, and Theorem 5.7 as an instance -/

/-- The selection `(B, R)` of a set of symbols `B` relative to a requirement set `R`
(Definition 4.1, ALG-027): the mark `1` on the complementary pairs on `B` and `0` on the others,
and the required types `R ∩ 𝕋_B`. -/
noncomputable def selectionOn (B : Set Sym) (R : Set Ty) : Selection k Ty :=
  ⟨{e | K.EdgeOn B e}.indicator 1, R ∩ K.typesOn B⟩

theorem selectionOn_marks (B : Set Sym) (R : Set Ty) :
    (K.selectionOn B R).marks = {e | K.EdgeOn B e}.indicator 1 :=
  rfl

theorem selectionOn_required (B : Set Sym) (R : Set Ty) :
    (K.selectionOn B R).required = R ∩ K.typesOn B :=
  rfl

/-- `E_{B,R} = E_{(B,R)}` on formal combinations of configurations (Definition 4.1, ALG-027). -/
theorem expectation_indicator_eq_selectionExpectation (R : Set Ty) (B : Set Sym) :
    K.expectation R (B.indicator 1) B = K.selectionExpectation (K.selectionOn B R) := by
  rw [expectation_indicator, project_eq_projectTypes]
  rfl

/-- `E_{B,R} = E_{(B,R)}` on `Λ(𝕂)` (Definition 4.1, ALG-027). -/
theorem algebraExpectation_eq_algebraSelectionExpectation (R : Set Ty) (B : Set Sym) :
    K.algebraExpectation R B = K.algebraSelectionExpectation (K.selectionOn B R) := by
  rw [← algebraExpectationAt_indicator, algebraExpectationAt, classExpectation,
    expectation_indicator_eq_selectionExpectation]
  rfl

/-- **Theorem 5.6(3), necessity** (ALG-340), on `Λ(𝕂)`: in a linear contraction system that
satisfies (C2) and (R), if `E_σ = E_{σ'}` on `Λ_L`, then `σ|_L = σ'|_L`. -/
theorem restriction_eq_of_algebraSelectionExpectation_eq (h2 : K.Natural) (hR : K.Realised)
    {L : Set Ty} {σ σ' : Selection k Ty}
    (h : ∀ x ∈ K.typedAlgebra L,
      K.algebraSelectionExpectation σ x = K.algebraSelectionExpectation σ' x) :
    K.restriction L σ = K.restriction L σ' :=
  K.restriction_eq_of_classSelectionExpectation_eq h2 hR (K.toAlgebraEnd_eq_iff.1 h)

/-- **Theorem 5.6(3)** (ALG-340) on `Λ(𝕂)`: under (C1), (C2) and (R), `E_σ = E_{σ'}` on `Λ_L`
exactly when `σ|_L = σ'|_L`. -/
theorem algebraSelectionExpectation_eq_iff (h1 : K.TypesKept) (h2 : K.Natural) (hR : K.Realised)
    {L : Set Ty} {σ σ' : Selection k Ty} :
    (∀ x ∈ K.typedAlgebra L,
      K.algebraSelectionExpectation σ x = K.algebraSelectionExpectation σ' x) ↔
      K.restriction L σ = K.restriction L σ' :=
  ⟨K.restriction_eq_of_algebraSelectionExpectation_eq h2 hR,
    fun h _ hx => K.algebraSelectionExpectation_eq_of_restriction_eq h1 h hx⟩

/-! ## Corollary 5.10: two requirement sets -/

/-- The symbol of a complementary pair is that of either of its types. -/
theorem edgeSymbol_mk {a b : Ty} (hab : K.Compl a b) : K.edgeSymbol s(a, b) = K.sym a := by
  classical
  simp [edgeSymbol, Sym2.lift_mk, K.sym_eq hab]

open Classical in
theorem indicator_edgeOn_eq {e : Sym2 Ty} {f : Sym} (h : K.edgeSymbol e = some f) (X : Set Sym) :
    {e | K.EdgeOn X e}.indicator (1 : Sym2 Ty → k) e = if f ∈ X then 1 else 0 := by
  by_cases hX : f ∈ X
  · rw [Set.indicator_of_mem ((K.edgeOn_iff h X).2 hX), ite_eq_left hX, Pi.one_apply]
  · rw [Set.indicator_of_notMem (fun h' => hX ((K.edgeOn_iff h X).1 h')), ite_eq_right hX]

theorem mem_typesOn_diff_iff {A B : Set Sym} {a : Ty} :
    a ∈ K.typesOn (A \ B) ↔ a ∈ K.typesOn A ∧ a ∉ K.typesOn B := by
  constructor
  · rintro ⟨f, ⟨hA, hB⟩, hf⟩
    refine ⟨⟨f, hA, hf⟩, fun ⟨g, hg, hg'⟩ => hB ?_⟩
    rwa [Option.some_injective _ (hf.symm.trans hg')]
  · rintro ⟨⟨f, hA, hf⟩, hB⟩
    exact ⟨f, ⟨hA, fun hfB => hB ⟨f, hfB, hf⟩⟩, hf⟩

/-- On a complementary pair `{a, b}`, the composite `(A, R₁) · (B, R₂)` and the selection
`(A ∪ B, R₂)` have one mark exactly when the pair has a type in `R₁` if it lies on `A ∩ B`. -/
theorem marks_mul_selectionOn_eq_iff {A B : Set Sym} {R₁ R₂ : Set Ty} {a b : Ty}
    (hab : K.Compl a b) :
    (K.selectionOn A R₁ * K.selectionOn B R₂).marks s(a, b) =
        (K.selectionOn (A ∪ B) R₂).marks s(a, b) ↔
      (K.IsEdge (A ∩ B) a b → a ∈ R₁ ∨ b ∈ R₁) := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (K.isSome_sym hab)
  have hfb : K.sym b = some f := (K.sym_eq hab).symm.trans hf
  have hsym : K.edgeSymbol s(a, b) = some f := (K.edgeSymbol_mk hab).trans hf
  have hedge : K.IsEdge (A ∩ B) a b ↔ f ∈ A ∧ f ∈ B := by
    constructor
    · rintro ⟨-, g, hg, hga⟩
      rw [hf, Option.some_inj] at hga
      rw [hga]
      exact hg
    · intro h
      exact ⟨hab, f, h, hf⟩
  have hfree : IsFree (R₁ ∩ K.typesOn A) s(a, b) ↔ ¬ (f ∈ A ∧ (a ∈ R₁ ∨ b ∈ R₁)) := by
    constructor
    · rintro h ⟨hA, hR | hR⟩
      · exact h a (Sym2.mem_mk_left a b) ⟨hR, (K.mem_typesOn_iff hf A).2 hA⟩
      · exact h b (Sym2.mem_mk_right a b) ⟨hR, (K.mem_typesOn_iff hfb A).2 hA⟩
    · intro h x hx hxq
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact h ⟨(K.mem_typesOn_iff hf A).1 hxq.2, Or.inl hxq.1⟩
      · exact h ⟨(K.mem_typesOn_iff hfb A).1 hxq.2, Or.inr hxq.1⟩
  rw [Selection.mul_marks, Pi.add_apply, selectionOn_required, selectionOn_marks,
    selectionOn_marks, selectionOn_marks, K.indicator_edgeOn_eq hsym, K.indicator_edgeOn_eq hsym,
    hedge]
  by_cases hF : IsFree (R₁ ∩ K.typesOn A) s(a, b)
  · rw [Selection.freeMarks_of_isFree hF, K.indicator_edgeOn_eq hsym]
    by_cases hA : f ∈ A
    · have hR : ¬ (a ∈ R₁ ∨ b ∈ R₁) := fun hR => hfree.1 hF ⟨hA, hR⟩
      by_cases hB : f ∈ B
      · simp [hA, hB, hR]
      · simp [hA, hB]
    · by_cases hB : f ∈ B <;> simp [hA, hB]
  · rw [Selection.freeMarks_of_not_isFree hF]
    have hR : f ∈ A ∧ (a ∈ R₁ ∨ b ∈ R₁) := not_not.1 (mt hfree.2 hF)
    simp [hR.1, hR.2]

/-- The composite `(A, R₁) · (B, R₂)` and the selection `(A ∪ B, R₂)` require the same types in
`L` exactly when `R₁ ∩ 𝕋_A ∩ L ⊆ R₂` and `R₂ ∩ 𝕋_{A∖B} ∩ L ⊆ R₁`. -/
theorem required_mul_selectionOn_iff {A B : Set Sym} {R₁ R₂ L : Set Ty} :
    (∀ a ∈ L, (a ∈ (K.selectionOn A R₁ * K.selectionOn B R₂).required ↔
        a ∈ (K.selectionOn (A ∪ B) R₂).required)) ↔
      R₁ ∩ K.typesOn A ∩ L ⊆ R₂ ∧ R₂ ∩ K.typesOn (A \ B) ∩ L ⊆ R₁ := by
  simp only [Selection.mul_required, selectionOn_required, K.typesOn_union, Set.mem_union,
    Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨fun a ha => ((h a ha.2).1 (Or.inl ha.1)).1, fun a ha => ?_⟩
    obtain ⟨⟨haR, haAB⟩, haL⟩ := ha
    obtain ⟨haA, haB⟩ := K.mem_typesOn_diff_iff.1 haAB
    rcases (h a haL).2 ⟨haR, Or.inl haA⟩ with h' | h'
    · exact h'.1
    · exact absurd h'.2 haB
  · rintro ⟨h₁, h₂⟩ a haL
    constructor
    · rintro (⟨haR, haA⟩ | ⟨haR, haB⟩)
      · exact ⟨h₁ ⟨⟨haR, haA⟩, haL⟩, Or.inl haA⟩
      · exact ⟨haR, Or.inr haB⟩
    · rintro ⟨haR, haA | haB⟩
      · by_cases haB : a ∈ K.typesOn B
        · exact Or.inr ⟨haR, haB⟩
        · exact Or.inl ⟨h₂ ⟨⟨haR, K.mem_typesOn_diff_iff.2 ⟨haA, haB⟩⟩, haL⟩, haA⟩
      · exact Or.inr ⟨haR, haB⟩

/-- **Corollary 5.10, the comparison of selections** (ALG-341): the composite `(A, R₁) · (B, R₂)`
and `(A ∪ B, R₂)` restrict to `L` alike exactly when (a) `R₁ ∩ 𝕋_A ∩ L ⊆ R₂` and
`R₂ ∩ 𝕋_{A∖B} ∩ L ⊆ R₁`, and (b) `L` is in the covering regime for `A ∩ B` and `R₁`. -/
theorem restriction_selectionOn_mul_eq_iff {A B : Set Sym} {R₁ R₂ L : Set Ty} :
    K.restriction L (K.selectionOn A R₁ * K.selectionOn B R₂) =
        K.restriction L (K.selectionOn (A ∪ B) R₂) ↔
      (R₁ ∩ K.typesOn A ∩ L ⊆ R₂ ∧ R₂ ∩ K.typesOn (A \ B) ∩ L ⊆ R₁) ∧
        K.Covering L (A ∩ B) R₁ :=
  K.restriction_eq_restriction_iff.trans (and_comm.trans (and_congr K.required_mul_selectionOn_iff
    ⟨fun h _ _ ha hb hedge => (K.marks_mul_selectionOn_eq_iff hedge.1).1 (h ha hb hedge.1) hedge,
      fun h _ _ ha hb hab => (K.marks_mul_selectionOn_eq_iff hab).2 (h ha hb)⟩))

/-- **Corollary 5.10** (ALG-341): the composite `(A, R₁) · (B, R₂)` marks twice the pairs on
`A ∩ B` with no type in `R₁`. -/
theorem marks_selectionOn_mul_selectionOn_of_isFree {A B : Set Sym} {R₁ R₂ : Set Ty}
    {e : Sym2 Ty} (hA : K.EdgeOn A e) (hB : K.EdgeOn B e) (he : IsFree R₁ e) :
    (K.selectionOn A R₁ * K.selectionOn B R₂).marks e = 2 := by
  rw [Selection.mul_marks, Pi.add_apply, selectionOn_required,
    Selection.freeMarks_of_isFree (q := R₁ ∩ K.typesOn A) fun a ha haq => he a ha haq.1,
    selectionOn_marks, selectionOn_marks,
    Set.indicator_of_mem (show e ∈ {e | K.EdgeOn A e} from hA),
    Set.indicator_of_mem (show e ∈ {e | K.EdgeOn B e} from hB), Pi.one_apply, one_add_one_eq_two]

/-- **Corollary 5.10, the composite** (ALG-341) on `Λ(𝕂)`: under (C1), (C2) and (C4),
`E_{B,R₂} E_{A,R₁} = E_σ` for `σ := (A, R₁) · (B, R₂)`. -/
theorem algebraExpectation_mul_algebraExpectation [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) (A B : Set Sym) (R₁ R₂ : Set Ty) :
    K.algebraExpectation R₂ B * K.algebraExpectation R₁ A =
      K.algebraSelectionExpectation (K.selectionOn A R₁ * K.selectionOn B R₂) := by
  rw [algebraExpectation_eq_algebraSelectionExpectation,
    algebraExpectation_eq_algebraSelectionExpectation, K.algebraSelectionExpectation_mul h1 h2 h4]

/-! ## On the series -/

section Series

variable [Infinite Pos]

/-- **Theorem 5.6(1)** (ALG-340) on the series `Λ(𝕂)[[z]]`: under (C1), (C2) and (C4),
`E_{σ'} E_σ = E_{σ·σ'}`, the operators applied coefficientwise. -/
theorem coefficientwise_algebraSelectionExpectation_comp [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) (σ σ' : Selection k Ty) (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.algebraSelectionExpectation σ')
        (coefficientwise (K.algebraSelectionExpectation σ) F) =
      coefficientwise (K.algebraSelectionExpectation (σ * σ')) F := by
  rw [← coefficientwise_mul, K.algebraSelectionExpectation_mul h1 h2 h4]

/-- **Theorem 5.6(1)** (ALG-340) on the series `Λ(𝕂)[[z]]`: `E_{(0,∅)}` is the identity. -/
theorem coefficientwise_algebraSelectionExpectation_one (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.algebraSelectionExpectation (1 : Selection k Ty)) F = F := by
  rw [algebraSelectionExpectation_one, coefficientwise_one]

/-- **Theorem 5.6(3)** (ALG-340) on the series: under (C1), `E_σ` maps `Λ_L[[z]]` into itself. -/
theorem coefficientwise_algebraSelectionExpectation_mem (h1 : K.TypesKept) (σ : Selection k Ty)
    {L : Set Ty} {F : PowerSeries K.ClassAlgebra} (hF : F ∈ seriesIn (K.typedAlgebra L)) :
    coefficientwise (K.algebraSelectionExpectation σ) F ∈ seriesIn (K.typedAlgebra L) :=
  coefficientwise_mem_seriesIn
    (fun _ hx => K.algebraSelectionExpectation_mem_typedAlgebra h1 σ hx) hF

/-- **Theorem 5.6(3)** (ALG-340) on the series: under (C1), `E_σ` depends on `Λ_L[[z]]` only on
`σ|_L`. -/
theorem coefficientwise_algebraSelectionExpectation_eq_of_restriction_eq (h1 : K.TypesKept)
    {L : Set Ty} {σ σ' : Selection k Ty} (h : K.restriction L σ = K.restriction L σ')
    {F : PowerSeries K.ClassAlgebra} (hF : F ∈ seriesIn (K.typedAlgebra L)) :
    coefficientwise (K.algebraSelectionExpectation σ) F =
      coefficientwise (K.algebraSelectionExpectation σ') F :=
  coefficientwise_eq_iff.2 (fun _ hx => K.algebraSelectionExpectation_eq_of_restriction_eq h1 h hx)
    F hF

/-- **Theorem 5.6(3), necessity** (ALG-340) on the series: under (C2) and (R), `E_σ = E_{σ'}` on
`Λ_L[[z]]` only if `σ|_L = σ'|_L`. -/
theorem restriction_eq_of_coefficientwise_eq (h2 : K.Natural) (hR : K.Realised) {L : Set Ty}
    {σ σ' : Selection k Ty}
    (h : ∀ F ∈ seriesIn (K.typedAlgebra L), coefficientwise (K.algebraSelectionExpectation σ) F =
      coefficientwise (K.algebraSelectionExpectation σ') F) :
    K.restriction L σ = K.restriction L σ' :=
  K.restriction_eq_of_algebraSelectionExpectation_eq h2 hR (coefficientwise_eq_iff.1 h)

/-- **Theorem 5.6(3)** (ALG-340) on the series: under (C1), (C2) and (R), `E_σ = E_{σ'}` on
`Λ_L[[z]]` exactly when `σ|_L = σ'|_L`. -/
theorem coefficientwise_algebraSelectionExpectation_eq_iff (h1 : K.TypesKept) (h2 : K.Natural)
    (hR : K.Realised) {L : Set Ty} {σ σ' : Selection k Ty} :
    (∀ F ∈ seriesIn (K.typedAlgebra L), coefficientwise (K.algebraSelectionExpectation σ) F =
        coefficientwise (K.algebraSelectionExpectation σ') F) ↔
      K.restriction L σ = K.restriction L σ' :=
  ⟨K.restriction_eq_of_coefficientwise_eq h2 hR,
    fun h _ hF => K.coefficientwise_algebraSelectionExpectation_eq_of_restriction_eq h1 h hF⟩

/-- **Corollary 5.10, the composite** (ALG-341) on the series: under (C1), (C2) and (C4),
`E_{B,R₂} E_{A,R₁} = E_σ` for `σ := (A, R₁) · (B, R₂)`, coefficientwise. -/
theorem coefficientwise_algebraExpectation_comp_eq_selection [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) (A B : Set Sym) (R₁ R₂ : Set Ty)
    (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.algebraExpectation R₂ B) (coefficientwise (K.algebraExpectation R₁ A) F) =
      coefficientwise (K.algebraSelectionExpectation (K.selectionOn A R₁ * K.selectionOn B R₂))
        F := by
  rw [← coefficientwise_mul, K.algebraExpectation_mul_algebraExpectation h1 h2 h4]

/-- **Corollary 5.10** (ALG-341) on the series: under (C1), (C2) and (C4),
`E_{B,R₂} E_{A,R₁} = E_{A ∪ B,R₂}` on `Λ_L[[z]]` if (a) `R₁ ∩ 𝕋_A ∩ L ⊆ R₂` and
`R₂ ∩ 𝕋_{A∖B} ∩ L ⊆ R₁`, and (b) `L` is in the covering regime for `A ∩ B` and `R₁`. -/
theorem coefficientwise_algebraExpectation_comp_eq_of [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) {A B : Set Sym} {R₁ R₂ L : Set Ty}
    (ha : R₁ ∩ K.typesOn A ∩ L ⊆ R₂ ∧ R₂ ∩ K.typesOn (A \ B) ∩ L ⊆ R₁)
    (hb : K.Covering L (A ∩ B) R₁) {F : PowerSeries K.ClassAlgebra}
    (hF : F ∈ seriesIn (K.typedAlgebra L)) :
    coefficientwise (K.algebraExpectation R₂ B) (coefficientwise (K.algebraExpectation R₁ A) F) =
      coefficientwise (K.algebraExpectation R₂ (A ∪ B)) F := by
  rw [K.coefficientwise_algebraExpectation_comp_eq_selection h1 h2 h4,
    algebraExpectation_eq_algebraSelectionExpectation]
  exact K.coefficientwise_algebraSelectionExpectation_eq_of_restriction_eq h1
    (K.restriction_selectionOn_mul_eq_iff.2 ⟨ha, hb⟩) hF

/-- **Corollary 5.10** (ALG-341) on the series, both directions: in a linear contraction system
that satisfies (C1), (C2), (C4) and (R), `E_{B,R₂} E_{A,R₁} = E_{A ∪ B,R₂}` on `Λ_L[[z]]` exactly
when (a) and (b) hold. -/
theorem coefficientwise_algebraExpectation_comp_eq_iff [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) (hR : K.Realised) {A B : Set Sym} {R₁ R₂ L : Set Ty} :
    (∀ F ∈ seriesIn (K.typedAlgebra L),
      coefficientwise (K.algebraExpectation R₂ B) (coefficientwise (K.algebraExpectation R₁ A) F) =
        coefficientwise (K.algebraExpectation R₂ (A ∪ B)) F) ↔
      (R₁ ∩ K.typesOn A ∩ L ⊆ R₂ ∧ R₂ ∩ K.typesOn (A \ B) ∩ L ⊆ R₁) ∧
        K.Covering L (A ∩ B) R₁ := by
  refine ⟨fun h => K.restriction_selectionOn_mul_eq_iff.1
    (K.restriction_eq_of_coefficientwise_eq h2 hR fun F hF => ?_),
    fun h _ hF => K.coefficientwise_algebraExpectation_comp_eq_of h1 h2 h4 h.1 h.2 hF⟩
  rw [← K.coefficientwise_algebraExpectation_comp_eq_selection h1 h2 h4,
    ← algebraExpectation_eq_algebraSelectionExpectation]
  exact h F hF

end Series

end LinearContractionSystem

end Contraction
