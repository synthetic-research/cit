import TranscendentalSyntaxMathlib.Algebra.ContextCardinals
import TranscendentalSyntaxMathlib.ContractionSystems.Markings
import TranscendentalSyntaxMathlib.ContractionSystems.Multiplicities

/-!
# Counting stages

Paper I (Structure) at main 3bba7dd3, Section 4.5: parts (1) and (2) of Corollary 4.36
(*Counting stages*, `cor:counting-stages`, STR-078), with the proofs of its appendix, and the
paper's text that it uses: before Corollary 4.35, the support of `(m, R)` and forgetting stage
marks `U_m`; before Corollary 4.36, the number `N_m(Δ)` of stage marks and the masses `μ_Y(C, d)`.
Part (1) holds for every contraction system with (C2), part (2) for every contraction system with
(C1)–(C4), and both for every groupoid `X` over `R_k`.

* `multiplicitySelection_support`: the support of `(m, R)` is `(|m|, R)`.
* `forgetStageMarks`: `U_m := U_{(m, R)} : Int_{(m, R)}(X) → Int_{(|m|, R)}(X)`; it keeps weights
  and degrees (`forgetStageMarks_keeps`).
* `Execution.stageMarkCount`: `N_m(Δ)`, the product of the numbers `m_f` over the free links of
  `Δ`; `Execution.markingCount_eq_stageMarkCount`: `N_{(m, R)}(Δ) = N_m(Δ)`, as a forced link has
  one mark; `Execution.one_le_stageMarkCount`: `N_m(Δ) ≥ 1`.
* `tsum_one_div_natCard_forgetStageMarks`: **Corollary 4.36(1)**,
  `∑_{[Γ]} 1/|Aut(Γ)| = N_m(Δ)/|Aut(Δ)|` over the classes with `U_m(Γ) ≅ Δ`, from Proposition
  4.20(2) (`tsum_one_div_natCard_forgetMarks`).
* `GroupoidOver.classMass`: `μ_Y(C, d) := ∑_{[y]} w(y)/|Aut(y)|`, over the classes of the objects
  over `C` of degree `d`; `GroupoidOver.classMass_eq_of_isEquivalence`: an equivalence over the base
  that keeps weights and degrees keeps it.
* `classMass_int_eq_tsum_markingCount`: the classes of `Int_σ(X)` grouped by the classes of their
  images under `U_σ`, `μ_{Int_σ(X)}(C, d) = ∑_{[Δ]} N_σ(Δ) w(Δ)/|Aut(Δ)|`;
  `classMass_int_multiplicitySelection`: the same for `(m, R)`, with `N_m`.
* `symbolStages` and `classMass_symbolStages`: **Corollary 4.36(2)** for `n ≥ 1`, through
  `foldl_int_symbolSelection`: the `n` stages are equivalent to one execution with the
  multiplicity `m := 1_{A_1} + ⋯ + 1_{A_n}` (Theorem 4.34(1) and Lemma 4.11(3));
  `classMass_eq_tsum_symbolSelection_empty`: **Corollary 4.36(2)** for `n = 0` (Theorem 4.34(2)).
* `sum_indicator_apply`: `m_f` is the number of the sets `A_i` that contain `f`;
  `support_sum_indicator`: the support of `m` is `A_1 ∪ ⋯ ∪ A_n`.

Readings of the paper's text:
* `U_m` is the map `U_σ` of Proposition 4.20 for `σ := (m, R)`, followed by the map that reads an
  execution of `|(m, R)|` as one of `(|m|, R)` (`intRelabel`), the identity on families,
  matchings, marks, residuals and morphisms: in Lean an execution of one selection is not one of
  the other.
* `N_m(Δ)` is defined for every execution: a free link is one whose pair of types has no type in
  `R`, and the symbol of a link is that of its pair of types (`pairSym`); a pair with no symbol
  counts `1`, and no link of an object of `Int_{(|m|, R)}(X)` has one.
* The classes over `C` of degree `d` are Lean's `classesOver d C`: those of the objects of degree
  `d` with a morphism from `C` to their image in `R_k`. The sums are unordered sums in `[0, ∞]`,
  with `0 · ∞ = 0`, and `|Aut(y)|` is the number of the morphisms `y → y`.
* In (2), the sets `A_1, …, A_n` are a list, and `Y` is `symbolStages h2 R X A₁ [A₂, …, Aₙ]`, `X`
  executed on `A₁` and then on each set of the list in turn, for `n ≥ 1`; for `n = 0`, `Y = X`, a
  separate statement, as `Int` changes the universes of a groupoid and `X` may lie in any. `m` is
  the sum over the list of the functions `1_{A_i}`, and `A_1 ∪ ⋯ ∪ A_n` the set of the symbols in
  one of its sets.
* "Each class counts once for each way of assigning its free links to stages that execute their
  symbols": `N_m(Δ)` multiplies the numbers `m_f`, and `m_f` is the number of the sets `A_i` that
  contain `f` (`sum_indicator_apply`).

The proofs are the paper's. Part (3), on stellar resolution, is by hand: it rests on Lemmas
"Stellar resolution is a contraction system" and "The stellar reading".

The package declarations used are `IsFree`, `Selection` with its constructor, its fields `marks`
and `required` and its monoid instance, and `Selection.ext`
(`TranscendentalSyntaxMathlib/Algebra/Selections.lean`); `GroupoidOver` with its fields `proj`,
`weight`, `degree`, `weight_eq_of_hom` and `degree_eq_of_hom`, the fields `Obj`, `groupoid`,
`finiteHom` and `over` of `GroupoidOver.Bundled`, `MapOver` with its fields `functor` and `iso`,
`MapOver.id`, `MapOver.comp`, `MapOver.comp_id`, and `MapOver.Keeps` with its fields `weight` and
`degree` and `MapOver.Keeps.comp` (`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`);
`IsoClasses`, `isoClass`, `isoClass_out`, `nonempty_hom_out`, `natCard_hom_self_eq`,
`ValuedGroupoid.classMap` and `ValuedGroupoid.natCard_hom_self_map`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`); `tsum_div_natCard_eq_tsum`
(`TranscendentalSyntaxMathlib/Algebra/FibredCardinality.lean`); `GroupoidOver.classesOver`
(`TranscendentalSyntaxMathlib/Algebra/Characters.lean`); `GroupoidOver.classesOverEquiv`
(`TranscendentalSyntaxMathlib/Algebra/ContextCardinals.lean`); `ContractionSystem`, `TypesKept`,
`Natural`, `Local`, `Staged`, `Configurations` with its fields `S` and `C` and its groupoid
instance, `ContractionSystem.GroupoidOver` and `ContractionSystem.MapOver`
(`TranscendentalSyntaxMathlib/ContractionSystems/PartialSystems.lean`); the fields `y`, `N`, `c`,
`one_le` and `le_marks` of `Marked`, and `pairTypes`
(`TranscendentalSyntaxMathlib/ContractionSystems/MarkedMatchings.lean`); `fam`, `Execution` with
its field `toMarked`, `int`, `intMap` and `intMap_keeps`
(`TranscendentalSyntaxMathlib/ContractionSystems/Families.lean`); `intMap_isEquivalence`
(`TranscendentalSyntaxMathlib/ContractionSystems/MapsAndEquivalences.lean`); `Selection.support`,
`Selection.support_marks`, `forgetMarks` and `forgetMarks_keeps`
(`TranscendentalSyntaxMathlib/ContractionSystems/ComparingSelections.lean`);
`Execution.markingCount`, `liftsMorphisms_forgetMarks`, `tsum_div_natCard_fiber` and
`tsum_one_div_natCard_forgetMarks`
(`TranscendentalSyntaxMathlib/ContractionSystems/Markings.lean`); and `pairSym`, `typesOn`,
`symbolSelection`, `multiplicityMarks`, `multiplicitySelection`, `multiplicitySelection_marks`,
`multiplicitySelection_add`, `multiplicitySelection_indicator`, `Execution.relabel`, `intRelabel`,
`intRelabel_rfl`, `intRelabel_keeps`, `intRelabel_isEquivalence`, `expandTo`,
`expandTo_isEquivalence`, `expandTo_keeps`, `loneMult`, `loneMult_isEquivalence` and
`loneMult_keeps` (`TranscendentalSyntaxMathlib/ContractionSystems/Multiplicities.lean`).
No core declaration is used.
-/

open CategoryTheory
open scoped ENNReal

universe u v w w' x x' u₁ v₁ u₂ v₂ u₃ v₃

namespace Contraction

namespace GroupoidOver

/-! ## Masses -/

variable {B : Type u₁} [Groupoid.{v₁} B] {Y : Type u₂} [Groupoid.{v₂} Y]
  {Y' : Type u₃} [Groupoid.{v₃} Y'] (X : GroupoidOver B ℝ≥0∞ Y) {X' : GroupoidOver B ℝ≥0∞ Y'}

/-- **The mass** `μ_X(K, n) := ∑_{[y]} w(y)/|Aut(y)| ∈ [0, ∞]` (Paper I, before Corollary 4.36,
`cor:counting-stages`): the sum over the classes of the objects of `X` over `K` of degree `n`, an
unordered sum in `[0, ∞]`. -/
noncomputable def classMass (K : B) (n : ℕ) : ℝ≥0∞ :=
  ∑' κ : X.classesOver n K, X.weight κ.1.out / Nat.card (κ.1.out ⟶ κ.1.out)

open Classical in
/-- The weight of an object of degree `n` over `K`, and `0` at the other objects. -/
noncomputable def weightOver (K : B) (n : ℕ) (y : Y) : ℝ≥0∞ :=
  if X.degree y = n ∧ Nonempty (K ⟶ X.proj.obj y) then X.weight y else 0

variable {X}

/-- `weightOver` is the same at isomorphic objects. -/
theorem weightOver_eq_of_hom (K : B) (n : ℕ) {y y' : Y} (f : y ⟶ y') :
    X.weightOver K n y' = X.weightOver K n y := by
  have h : (X.degree y' = n ∧ Nonempty (K ⟶ X.proj.obj y')) ↔
      (X.degree y = n ∧ Nonempty (K ⟶ X.proj.obj y)) := by
    rw [X.degree_eq_of_hom f]
    exact and_congr_right fun _ =>
      ⟨fun ⟨g⟩ => ⟨g ≫ X.proj.map (Groupoid.inv f)⟩, fun ⟨g⟩ => ⟨g ≫ X.proj.map f⟩⟩
  unfold weightOver
  rw [X.weight_eq_of_hom f]
  by_cases h1 : X.degree y = n ∧ Nonempty (K ⟶ X.proj.obj y)
  · rw [ite_eq_left (h.2 h1), ite_eq_left h1]
  · rw [ite_eq_right (fun h' => h1 (h.1 h')), ite_eq_right h1]

/-- A map over `B` that keeps weights and degrees keeps `weightOver`. -/
theorem weightOver_map (φ : MapOver X X') (hφ : φ.Keeps) (K : B) (n : ℕ) (y : Y) :
    X'.weightOver K n (φ.functor.obj y) = X.weightOver K n y := by
  have h : (X'.degree (φ.functor.obj y) = n ∧ Nonempty (K ⟶ X'.proj.obj (φ.functor.obj y))) ↔
      (X.degree y = n ∧ Nonempty (K ⟶ X.proj.obj y)) := by
    rw [hφ.degree y]
    exact and_congr_right fun _ =>
      ⟨fun ⟨g⟩ => ⟨g ≫ (φ.iso.app y).inv⟩, fun ⟨g⟩ => ⟨g ≫ (φ.iso.app y).hom⟩⟩
  unfold weightOver
  rw [hφ.weight y]
  by_cases h1 : X.degree y = n ∧ Nonempty (K ⟶ X.proj.obj y)
  · rw [ite_eq_left (h.2 h1), ite_eq_left h1]
  · rw [ite_eq_right (fun h' => h1 (h.1 h')), ite_eq_right h1]

/-- **A sum over the classes over `K` of degree `n`**, with a factor `N`, is the sum over all the
classes with the weights `weightOver`. -/
theorem tsum_classesOver_mul (N : Y → ℝ≥0∞) (K : B) (n : ℕ) :
    ∑' κ : X.classesOver n K, N κ.1.out * X.weight κ.1.out / Nat.card (κ.1.out ⟶ κ.1.out) =
      ∑' κ : IsoClasses Y, N κ.out * X.weightOver K n κ.out / Nat.card (κ.out ⟶ κ.out) := by
  refine (tsum_subtype (X.classesOver n K)
    (fun κ => N κ.out * X.weight κ.out / Nat.card (κ.out ⟶ κ.out))).trans
      (tsum_congr fun κ => ?_)
  by_cases h : κ ∈ X.classesOver n K
  · rw [Set.indicator_of_mem h, weightOver,
      ite_eq_left (show X.degree κ.out = n ∧ Nonempty (K ⟶ X.proj.obj κ.out) from h)]
  · rw [Set.indicator_of_notMem h, weightOver,
      ite_eq_right (show ¬(X.degree κ.out = n ∧ Nonempty (K ⟶ X.proj.obj κ.out)) from h),
      mul_zero, ENNReal.zero_div]

/-- `μ_X(K, n)` is the sum over all the classes with the weights `weightOver`. -/
theorem classMass_eq_tsum (K : B) (n : ℕ) :
    X.classMass K n = ∑' κ : IsoClasses Y, X.weightOver K n κ.out / Nat.card (κ.out ⟶ κ.out) := by
  have h := tsum_classesOver_mul (X := X) (fun _ => 1) K n
  simp only [one_mul] at h
  exact h

/-- **An equivalence over `B` that keeps weights and degrees keeps the masses** (Paper I, before
Corollary 4.36): it is a bijection between the classes over `K` of degree `n`, with the same
weights and automorphism groups of the same order. -/
theorem classMass_eq_of_isEquivalence (φ : MapOver X X') [φ.functor.IsEquivalence]
    (hφ : φ.Keeps) (K : B) (n : ℕ) : X'.classMass K n = X.classMass K n := by
  refine ((classesOverEquiv φ hφ.degree n K).tsum_eq
    (fun κ' => X'.weight κ'.1.out / Nat.card (κ'.1.out ⟶ κ'.1.out))).symm.trans
      (tsum_congr fun κ => ?_)
  obtain ⟨h⟩ := nonempty_hom_out (φ.functor.obj κ.1.out)
  show X'.weight (isoClass (φ.functor.obj κ.1.out)).out /
      Nat.card ((isoClass (φ.functor.obj κ.1.out)).out ⟶
        (isoClass (φ.functor.obj κ.1.out)).out) = _
  rw [← X'.weight_eq_of_hom h, hφ.weight, natCard_hom_self_eq h,
    ValuedGroupoid.natCard_hom_self_map (Functor.FullyFaithful.ofFullyFaithful φ.functor)]

end GroupoidOver

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  (K : ContractionSystem Sym Ty Conf)

/-! ## The support of `(m, R)` and forgetting stage marks -/

/-- **The support of `(m, R)` is `(|m|, R)`** (Paper I, before Corollary 4.35): both give one mark
to exactly the pairs of complementary types on a symbol of `|m|`, and both require
`R ∩ 𝕋_{|m|}`. -/
theorem multiplicitySelection_support (R : Set Ty) (m : Sym → ℕ) :
    (K.multiplicitySelection R m).support = K.symbolSelection R (Function.support m) := by
  classical
  refine Selection.ext (funext fun e => ?_) rfl
  rw [Selection.support_marks, multiplicitySelection_marks]
  simp only [multiplicityMarks, symbolSelection, Function.mem_support]
  cases K.pairSym e with
  | none => simp
  | some f =>
    simp only [Option.elim_some]
    split_ifs <;> omega

variable {K}

variable (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged) (R : Set Ty)
  (m : Sym → ℕ) {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- **Forgetting stage marks** (Paper I, before Corollary 4.35):
`U_m := U_{(m, R)} : Int_{(m, R)}(X) → Int_{(|m|, R)}(X)`, `(Δ, c) ↦ Δ`, the map `U_σ` of
Proposition 4.20 for `σ := (m, R)`, read into `Int_{(|m|, R)}(X)` through `|(m, R)| = (|m|, R)`. -/
noncomputable def forgetStageMarks :
    MapOver (int h2 (K.multiplicitySelection R m) X)
      (int h2 (K.symbolSelection R (Function.support m)) X) :=
  (forgetMarks h2).comp (intRelabel h2 (K.multiplicitySelection_support R m))

/-- `U_m` keeps weights and degrees. -/
theorem forgetStageMarks_keeps : (forgetStageMarks h2 R m (X := X)).Keeps :=
  (forgetMarks_keeps h2).comp (intRelabel_keeps h2 _)

open Classical in
/-- **The number of stage marks** `N_m(Δ)` of an execution `Δ` (Paper I, before Corollary 4.36):
the product of the numbers `m_f` over the free links of `Δ`, relative to `R`, with `f` the symbol
of each link. A pair of types with no symbol counts `1`; no link of an object of
`Int_{(|m|, R)}(X)` has one. -/
noncomputable def Execution.stageMarkCount {τ : Selection ℕ Ty} (Δ : Execution τ X) : ℕ :=
  ∏ t ∈ Δ.toMarked.N with IsFree R (K.pairTypes ((fam X).over.proj.obj Δ.toMarked.y).C t),
    (K.pairSym (K.pairTypes ((fam X).over.proj.obj Δ.toMarked.y).C t)).elim 1 m

/-- `N_m` of an execution read through an equation of selections is that of the execution. -/
theorem Execution.stageMarkCount_relabel {σ τ : Selection ℕ Ty} (h : σ = τ) (Δ : Execution σ X) :
    (Δ.relabel h).stageMarkCount R m = Δ.stageMarkCount R m :=
  rfl

/-- **`N_{(m, R)}(Δ) = N_m(Δ)`** (Paper I, appendix, proof of Corollary 4.36(1)): a link of an
object `Δ` of `Int_{|(m, R)|}(X)` has `m_f` markings if it is free and one if it is forced. -/
theorem Execution.markingCount_eq_stageMarkCount
    (Δ : Execution (K.multiplicitySelection R m).support X) :
    Δ.markingCount = Δ.stageMarkCount R m := by
  classical
  rw [Execution.markingCount, Execution.stageMarkCount, Finset.prod_filter]
  refine Finset.prod_congr rfl fun t ht => ?_
  have hle := (Δ.toMarked.one_le t ht).trans (Δ.toMarked.le_marks t ht)
  rw [Selection.support_marks, multiplicitySelection_marks] at hle
  rw [multiplicitySelection_marks]
  revert hle
  generalize K.pairTypes ((fam X).over.proj.obj Δ.toMarked.y).C t = e
  simp only [multiplicityMarks]
  cases K.pairSym e with
  | none => simp
  | some f =>
    simp only [Option.elim_some]
    split_ifs <;> omega

/-- **`N_m(Δ) ≥ 1`** (Paper I, appendix, proof of Corollary 4.36(2)): every link of an object of
`Int_{(|m|, R)}(X)` is on a symbol `f` of `|m|`, with `m_f ≥ 1`. -/
theorem Execution.one_le_stageMarkCount
    (Δ : Execution (K.symbolSelection R (Function.support m)) X) :
    1 ≤ Δ.stageMarkCount R m := by
  classical
  rw [Nat.one_le_iff_ne_zero, Execution.stageMarkCount, Finset.prod_ne_zero_iff]
  intro t ht
  have hle := (Δ.toMarked.one_le t (Finset.mem_filter.1 ht).1).trans
    (Δ.toMarked.le_marks t (Finset.mem_filter.1 ht).1)
  revert hle
  generalize K.pairTypes ((fam X).over.proj.obj Δ.toMarked.y).C t = e
  simp only [symbolSelection, Function.mem_support]
  cases K.pairSym e with
  | none => simp
  | some f =>
    simp only [Option.elim_some]
    split_ifs <;> omega

/-! ## Corollary 4.36(1) -/

/-- `U_σ` read into `Int_τ(X)` through `|σ| = τ`: the classes `[Γ]` of `Int_σ(X)` that it sends to
the class of `Δ` add up as those that `U_σ` sends to the class of `Δ`. -/
theorem tsum_one_div_natCard_forgetMarks_relabel {σ τ : Selection ℕ Ty} (hτ : σ.support = τ)
    (Δ : (int h2 τ X).Obj) :
    ∑' κ : ValuedGroupoid.classMap ((forgetMarks h2).comp (intRelabel h2 hτ)).functor ⁻¹'
        {isoClass Δ}, 1 / (Nat.card (κ.1.out ⟶ κ.1.out) : ℝ≥0∞) =
      Execution.markingCount (Execution.relabel hτ.symm Δ) / Nat.card (Δ ⟶ Δ) := by
  subst hτ
  rw [intRelabel_rfl, Contraction.MapOver.comp_id]
  exact tsum_one_div_natCard_forgetMarks h2 Δ

/-- **Paper I, Corollary 4.36(1)**: for an object `Δ` of `Int_{(|m|, R)}(X)`, the classes `[Γ]` of
`Int_{(m, R)}(X)` with `U_m(Γ) ≅ Δ` satisfy `∑_{[Γ]} 1/|Aut(Γ)| = N_m(Δ)/|Aut(Δ)|`, in
`[0, ∞]`. -/
theorem tsum_one_div_natCard_forgetStageMarks
    (Δ : (int h2 (K.symbolSelection R (Function.support m)) X).Obj) :
    ∑' κ : ValuedGroupoid.classMap (forgetStageMarks h2 R m (X := X)).functor ⁻¹'
        {isoClass Δ}, 1 / (Nat.card (κ.1.out ⟶ κ.1.out) : ℝ≥0∞) =
      Execution.stageMarkCount R m Δ / Nat.card (Δ ⟶ Δ) := by
  rw [← Execution.stageMarkCount_relabel R m (K.multiplicitySelection_support R m).symm Δ,
    ← Execution.markingCount_eq_stageMarkCount]
  exact tsum_one_div_natCard_forgetMarks_relabel h2 (K.multiplicitySelection_support R m) Δ

/-! ## Corollary 4.36(2) -/

/-- **The mass of `Int_σ(X)` by the classes of `Int_{|σ|}(X)`** (Paper I, appendix, proof of
Corollary 4.36(2), for every selection `σ`): grouping the classes of `Int_σ(X)` over `C` of degree
`d` by the classes of their images under `U_σ`, which have the same residual, weight and degree,
`μ_{Int_σ(X)}(C, d) = ∑_{[Δ]} N_σ(Δ) w(Δ)/|Aut(Δ)|`, over the classes of `Int_{|σ|}(X)` over `C`
of degree `d`. -/
theorem classMass_int_eq_tsum_markingCount (σ : Selection ℕ Ty) (C : K.Configurations) (d : ℕ) :
    (int h2 σ X).over.classMass C d =
      ∑' κ : (int h2 σ.support X).over.classesOver d C,
        Execution.markingCount κ.1.out * (int h2 σ.support X).over.weight κ.1.out /
          Nat.card (κ.1.out ⟶ κ.1.out) := by
  rw [GroupoidOver.classMass_eq_tsum,
    tsum_div_natCard_eq_tsum (π := (forgetMarks h2 (σ := σ) (X := X)).functor)
      ((int h2 σ X).over.weightOver C d) (fun f => GroupoidOver.weightOver_eq_of_hom C d f)
      Quotient.out isoClass_out,
    GroupoidOver.tsum_classesOver_mul (X := (int h2 σ.support X).over)
      (fun y : (int h2 σ.support X).Obj => (Execution.markingCount y : ℝ≥0∞))]
  refine tsum_congr fun l => ?_
  rw [tsum_div_natCard_fiber h2 l.out ((int h2 σ X).over.weightOver C d)
    (c := (int h2 σ.support X).over.weightOver C d l.out) fun a =>
      (GroupoidOver.weightOver_map (forgetMarks h2 (σ := σ) (X := X)) (forgetMarks_keeps h2) C d
        a.1).symm.trans (congrArg ((int h2 σ.support X).over.weightOver C d) a.2)]

/-- **The mass of `Int_{(m, R)}(X)` by the classes of `Int_{(|m|, R)}(X)`** (Paper I, appendix,
proof of Corollary 4.36(2)): `μ_{Int_{(m, R)}(X)}(C, d) = ∑_{[Δ]} N_m(Δ) w(Δ)/|Aut(Δ)|`, for a
selection `τ` equal to `|(m, R)|`. -/
theorem classMass_int_multiplicitySelection {τ : Selection ℕ Ty}
    (hτ : (K.multiplicitySelection R m).support = τ) (C : K.Configurations) (d : ℕ) :
    (int h2 (K.multiplicitySelection R m) X).over.classMass C d =
      ∑' κ : (int h2 τ X).over.classesOver d C,
        Execution.stageMarkCount R m κ.1.out * (int h2 τ X).over.weight κ.1.out /
          Nat.card (κ.1.out ⟶ κ.1.out) := by
  subst hτ
  rw [classMass_int_eq_tsum_markingCount h2]
  exact tsum_congr fun κ => by rw [Execution.markingCount_eq_stageMarkCount R m κ.1.out]

open Classical in
/-- `m_f` is the number of the sets `A_i` that contain `f`, for `m := 1_{A_1} + ⋯ + 1_{A_n}`
(Paper I, appendix, proof of Corollary 4.36(2)). -/
theorem sum_indicator_apply (As : List (Set Sym)) (f : Sym) :
    (As.map fun B => B.indicator (1 : Sym → ℕ)).sum f = As.countP fun B => f ∈ B := by
  induction As with
  | nil => simp
  | cons A As ih =>
    rw [List.map_cons, List.sum_cons, Pi.add_apply, ih, List.countP_cons]
    by_cases h : f ∈ A
    · rw [Set.indicator_of_mem h, Pi.one_apply, ite_eq_left (decide_eq_true h)]
      omega
    · rw [Set.indicator_of_notMem h, ite_eq_right fun h' => h (of_decide_eq_true h')]
      omega

/-- The support of `1_{A_1} + ⋯ + 1_{A_n}` is `A_1 ∪ ⋯ ∪ A_n`. -/
theorem support_sum_indicator (As : List (Set Sym)) :
    Function.support (As.map fun B => B.indicator (1 : Sym → ℕ)).sum = {f | ∃ B ∈ As, f ∈ B} := by
  ext f
  rw [Function.mem_support, sum_indicator_apply, Set.mem_ofPred_eq, ne_eq, List.countP_eq_zero]
  simp

include h1 h3 h4 in
/-- `Int_{A_n}(⋯Int_{A_1}(Y))`, relative to `R`, for a groupoid `Y` equivalent to
`Int_{(m₀, R)}(X)` over `R_k`, is equivalent to `Int_{(m₀ + 1_{A_1} + ⋯ + 1_{A_n}, R)}(X)` over
`R_k`, keeping weights and degrees (Paper I, appendix, proof of Corollary 4.36(2)): by Theorem
4.34(1) at each stage, and Lemma 4.11(3). -/
theorem foldl_int_symbolSelection (As : List (Set Sym)) :
    ∀ (Y : GroupoidOver.{u, v, w, w', max (u + 1) v x, max u x'} K) (m₀ : Sym → ℕ)
      (E : MapOver Y (int h2 (K.multiplicitySelection R m₀) X)), E.functor.IsEquivalence →
      E.Keeps → ∃ E' : MapOver (As.foldl (fun Y B => int h2 (K.symbolSelection R B) Y) Y)
          (int h2 (K.multiplicitySelection R
            (m₀ + (As.map fun B => B.indicator (1 : Sym → ℕ)).sum)) X),
        E'.functor.IsEquivalence ∧ E'.Keeps := by
  induction As with
  | nil =>
    intro Y m₀ E hE hk
    have h : K.multiplicitySelection R m₀ = K.multiplicitySelection R
        (m₀ + (([] : List (Set Sym)).map fun B => B.indicator (1 : Sym → ℕ)).sum) := by
      rw [List.map_nil, List.sum_nil, add_zero]
    have := intRelabel_isEquivalence h2 h (X := X)
    show ∃ E' : MapOver Y _, E'.functor.IsEquivalence ∧ E'.Keeps
    exact ⟨E.comp (intRelabel h2 h), inferInstanceAs (Functor.IsEquivalence (_ ⋙ _)),
      hk.comp (intRelabel_keeps h2 h)⟩
  | cons B Bs ih =>
    intro Y m₀ E hE hk
    have h : K.multiplicitySelection R m₀ * K.symbolSelection R B =
        K.multiplicitySelection R (m₀ + B.indicator 1) := by
      rw [← multiplicitySelection_indicator, multiplicitySelection_add]
    have h5 := intMap_isEquivalence h2 (K.symbolSelection R B) E
    have h6 := expandTo_isEquivalence h1 h2 h3 h4 h (X := X)
    obtain ⟨E', hE', hk'⟩ := ih (int h2 (K.symbolSelection R B) Y) (m₀ + B.indicator 1)
      ((intMap E h2 _).comp (expandTo h1 h2 h3 h4 h))
      (inferInstanceAs (Functor.IsEquivalence (_ ⋙ _)))
      ((intMap_keeps E h2 _ hk).comp (expandTo_keeps h1 h2 h3 h4 h))
    have h' : K.multiplicitySelection R
        (m₀ + B.indicator 1 + (Bs.map fun B => B.indicator (1 : Sym → ℕ)).sum) =
          K.multiplicitySelection R
            (m₀ + ((B :: Bs).map fun B => B.indicator (1 : Sym → ℕ)).sum) := by
      rw [List.map_cons, List.sum_cons, add_assoc]
    have := intRelabel_isEquivalence h2 h' (X := X)
    show ∃ E'' : MapOver (Bs.foldl (fun Y A => int h2 (K.symbolSelection R A) Y)
        (int h2 (K.symbolSelection R B) Y)) _, E''.functor.IsEquivalence ∧ E''.Keeps
    exact ⟨E'.comp (intRelabel h2 h'), inferInstanceAs (Functor.IsEquivalence (_ ⋙ _)),
      hk'.comp (intRelabel_keeps h2 h')⟩

variable (X) in
/-- `Int_{A_n}(⋯Int_{A_1}(X))` (Paper I, Corollary 4.36(2)): the execution of `X` on `A_1`, then
on `A_2`, and so on to `A_n`, each relative to `R`, for the list `A_1 :: [A_2, …, A_n]`. -/
noncomputable def symbolStages (A : Set Sym) (As : List (Set Sym)) :
    GroupoidOver.{u, v, w, w', max (u + 1) v x, max u x'} K :=
  As.foldl (fun Y B => int h2 (K.symbolSelection R B) Y) (int h2 (K.symbolSelection R A) X)

include h1 h3 h4 in
/-- **Paper I, Corollary 4.36(2)**, for `n ≥ 1`: for sets of symbols `A_1, …, A_n`,
`m := 1_{A_1} + ⋯ + 1_{A_n}` and `Y` the execution of `X` on `A_1`, then on `A_2`, and so on to
`A_n`, each relative to `R`, `μ_Y(C, d) = ∑_{[Δ]} N_m(Δ) w(Δ)/|Aut(Δ)|`, summed over the classes
of `Int_{(A_1 ∪ ⋯ ∪ A_n, R)}(X)` over `C` of degree `d`. -/
theorem classMass_symbolStages (A : Set Sym) (As : List (Set Sym)) (C : K.Configurations) (d : ℕ) :
    (symbolStages h2 R X A As).over.classMass C d =
      ∑' κ : (int h2 (K.symbolSelection R {f | ∃ B ∈ A :: As, f ∈ B}) X).over.classesOver d C,
        Execution.stageMarkCount R ((A :: As).map fun B => B.indicator (1 : Sym → ℕ)).sum
            κ.1.out *
          (int h2 (K.symbolSelection R {f | ∃ B ∈ A :: As, f ∈ B}) X).over.weight κ.1.out /
            Nat.card (κ.1.out ⟶ κ.1.out) := by
  obtain ⟨E, hE, hk⟩ := foldl_int_symbolSelection h1 h2 h3 h4 R As
    (int h2 (K.symbolSelection R A) X) (A.indicator 1)
    (intRelabel h2 (K.multiplicitySelection_indicator R A).symm)
    (intRelabel_isEquivalence h2 _) (intRelabel_keeps h2 _)
  rw [symbolStages, ← GroupoidOver.classMass_eq_of_isEquivalence E hk]
  have hm : A.indicator (1 : Sym → ℕ) + (As.map fun B => B.indicator (1 : Sym → ℕ)).sum =
      ((A :: As).map fun B => B.indicator (1 : Sym → ℕ)).sum := by
    rw [List.map_cons, List.sum_cons]
  rw [hm]
  exact classMass_int_multiplicitySelection h2 R _ ((K.multiplicitySelection_support R _).trans
    (congrArg (K.symbolSelection R) (support_sum_indicator (A :: As)))) C d

include h4 in
/-- **Paper I, Corollary 4.36(2)**, for `n = 0`: `Y = X` and `m = 0`, and the sum is over the
classes of `Int_{(∅, R)}(X)` over `C` of degree `d`, by Theorem 4.34(2). -/
theorem classMass_eq_tsum_symbolSelection_empty (C : K.Configurations) (d : ℕ) :
    X.over.classMass C d =
      ∑' κ : (int h2 (K.symbolSelection R ∅) X).over.classesOver d C,
        Execution.stageMarkCount R 0 κ.1.out *
          (int h2 (K.symbolSelection R ∅) X).over.weight κ.1.out /
            Nat.card (κ.1.out ⟶ κ.1.out) := by
  have := loneMult_isEquivalence h2 h4 R (X := X)
  rw [← GroupoidOver.classMass_eq_of_isEquivalence (loneMult h2 h4 R (X := X))
    (loneMult_keeps h2 h4 R)]
  exact classMass_int_multiplicitySelection h2 R 0 ((K.multiplicitySelection_support R 0).trans
    (by rw [Function.support_zero])) C d

end ContractionSystem

end Contraction
