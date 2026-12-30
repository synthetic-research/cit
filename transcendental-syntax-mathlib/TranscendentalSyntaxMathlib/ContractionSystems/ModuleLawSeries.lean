import TranscendentalSyntaxMathlib.ContractionSystems.ClassSeries
import TranscendentalSyntaxMathlib.ContractionSystems.ModuleLaw

/-!
# Exact conditions on the series

Paper II (Algebra) at main 0e8f3800, Theorem 5.14, *Exact conditions* (ALG-053), on the
configuration algebra `Λ(𝕂)` and on its series, in a linear contraction system (Definition 3.1,
ALG-013) that satisfies (C2), with infinitely many positions, so that `Λ(𝕂)` is an algebra. Write
`E_B := E_{B,R}` and `Img := Img_{B,R}`.

* (1) *Image.* `coefficientwise_algebraExpectation_mem_image`: `E_B[F] ∈ Img[[z]]` for every
  series `F`. `coefficientwise_algebraExpectation_eq_self_of_covering`: `E_B[G] = G` for every
  `G ∈ (Img ∩ Λ_L)[[z]]` if `L` is in the covering regime for `B` and `R`; under (R), only then
  (`coefficientwise_algebraExpectation_eq_self_iff`).
* (2) *Module law.* `coefficientwise_algebraExpectation_mul_of_noPositionOn`: under (C3),
  `E_B[F G] = E_B[F] G` for every series `F` and every series `G` with no position on `B`
  (`noPositionAlgebra B`). `coefficientwise_algebraExpectation_mul_of_full`: under (C1) and (C3),
  the identity holds for every `F ∈ Λ_L[[z]]` and `G ∈ (Img ∩ Λ_L)[[z]]` when `L` is in the full
  regime for `B` and `R`; and only then if products are realised
  (`coefficientwise_algebraExpectation_module_law_iff`).

Each statement is first proved on `Λ(𝕂)`, for combinations `F` and `G` read in classes
(`algebraExpectation_mem_imageAlgebra`, `algebraExpectation_eq_self_of_covering`,
`algebraExpectation_eq_self_iff`, `algebraExpectation_mul_of_noPositionOn`,
`algebraExpectation_mul_of_full`, `algebraExpectation_module_law_iff`), and passed to the series
by `coefficientwise_eq_iff` and `coefficientwise_mul_eq_iff`. On `Λ(𝕂)` the module law is
bilinear (`algebra_module_law_of_single`), and on two classes it is the module law on
representatives on disjoint positions (`algebraExpectation_single_mul_single`): the product of two
classes is the class of the product of such representatives, and `E_{B,R}` keeps the positions
(`expectation_mem_supported_positions`). The closing sentence, for stellar resolution without
labels, is `listSystem_axioms`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ListContractionSystem.lean`).

The package declarations used are `LinearContractionSystem` with `TypesKept`, `Natural`, `Local`,
`Realised` and `mem_positions_smul`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `mem_pairs`,
`positions_of_mem_support`, `Kept` and `expectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `kept_smul_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`); `Covering`, `Full`, `TypesIn`,
`typesIn_smul_iff`, `out_mk_iff`, `expectation_indicator`, `classExpectation_mem_image`,
`classExpectation_eq_self_of_covering` and `classExpectation_eq_self_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`); `mulRight`,
`mulRight_single`, `NoPositionOn`, `ProductsRealised`, `locExp_weighted_mem_supported_of`,
`expectation_mulRight_of_noPositionOn`, `expectation_mulRight_of_full` and
`full_of_toOrbits_expectation_mul`
(`TranscendentalSyntaxMathlib/ContractionSystems/ModuleLaw.lean`); `classOf`, `classOf_mul_classOf`,
`exists_classOf_eq`, `classOf_rep`, `ClassAlgebra`, `toClassAlgebra` and `toClassAlgebra_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `algebraExpectation`,
`algebraExpectation_toClassAlgebra` and `toClassAlgebra_mapDomain_mul`
(`TranscendentalSyntaxMathlib/ContractionSystems/RequiredPositionSeries.lean`);
`MultiplicityOperators.coefficientwise` with `coeff_coefficientwise` and `coefficientwise_one`,
and `coefficientwise_C`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`); and `seriesIn`,
`C_mem_seriesIn`, `coefficientwise_eq_iff`, `coefficientwise_mul_eq_iff`, `supportedAlgebra`,
`typedAlgebra`, `imageAlgebra`, `toAlgebraEnd`, `toAlgebraEnd_eq_iff`, `project_mem_supported_of`
and their lemmas (`TranscendentalSyntaxMathlib/ContractionSystems/ClassSeries.lean`). No core
declaration is used.
-/

namespace Contraction

open PowerSeries MultiplicityOperators

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## Supports -/

/-- The combinations of the classes of configurations with no position on `B`. -/
noncomputable def noPositionAlgebra (B : Set Sym) : Submodule k K.ClassAlgebra :=
  K.supportedAlgebra {c | K.NoPositionOn B (K.rep c)}

theorem noPositionOn_smul_iff {B : Set Sym} (π : Equiv.Perm Pos) (C : Conf) :
    K.NoPositionOn B (π • C) ↔ K.NoPositionOn B C := by
  constructor
  · intro h p hp
    rw [← K.typ_smul π C p]
    exact h (π p) (K.mem_positions_smul.2 hp)
  · intro h q hq
    have hq' : π (π.symm q) ∈ K.positions (π • C) := by rwa [Equiv.apply_symm_apply]
    rw [← Equiv.apply_symm_apply π q, K.typ_smul]
    exact h _ (K.mem_positions_smul.1 hq')

/-- `Img ∩ Λ_L` is supported on the classes with no position required on `B` and their types in
`L`. -/
theorem imageAlgebra_inf_typedAlgebra (R L : Set Ty) (B : Set Sym) :
    K.imageAlgebra R B ⊓ K.typedAlgebra L =
      K.supportedAlgebra {c | K.Kept R B (K.rep c) ∧ K.TypesIn L (K.rep c)} := by
  ext x
  rw [Submodule.mem_inf, imageAlgebra, typedAlgebra, mem_supportedAlgebra, mem_supportedAlgebra,
    mem_supportedAlgebra, Finsupp.mem_supported, Finsupp.mem_supported, Finsupp.mem_supported]
  exact Set.subset_inter_iff.symm

/-- `E_{(τ,B),R}` keeps the positions: every configuration in `E_{(τ,B),R}[C]` has its positions
among those of `C`. -/
theorem expectation_mem_supported_positions (R : Set Ty) (τ : Sym → k) (B : Set Sym) (C : Conf) :
    K.expectation R τ B (Finsupp.single C 1) ∈
      Finsupp.supported k k {D | K.positions D ⊆ K.positions C} := by
  rw [expectation, mul_apply_eq_comp, forced, free, ← weighted_add]
  refine K.project_mem_supported_of R B (K.locExp_weighted_mem_supported_of
    (S := fun D => K.positions D ⊆ K.positions C) (fun D hD P hP D' hD' => ?_) _
    (Finsupp.single_mem_supported k 1
      (show K.positions C ⊆ K.positions C from Finset.Subset.refl _)))
  rw [K.positions_of_mem_support ((K.mem_pairs).1 hP) hD']
  exact Finset.sdiff_subset.trans hD

/-! ## (1) on the configuration algebra -/

/-- **Theorem 5.14(1), image, on `Λ(𝕂)`** (ALG-053): `E_{B,R}` takes its values in `Img`. -/
theorem algebraExpectation_mem_imageAlgebra (R : Set Ty) (B : Set Sym) (x : K.ClassAlgebra) :
    K.algebraExpectation R B x ∈ K.imageAlgebra R B :=
  K.toAlgebraEnd_mem_supportedAlgebra_of_forall (fun g => K.classExpectation_mem_image R _ B g) x

/-- **Theorem 5.14(1), sufficiency, on `Λ(𝕂)`** (ALG-053): if `L` is in the covering regime for `B`
and `R`, then `E_{B,R}` fixes `Img ∩ Λ_L`. -/
theorem algebraExpectation_eq_self_of_covering {L R : Set Ty} {B : Set Sym}
    (hL : K.Covering L B R) {x : K.ClassAlgebra} (hx : x ∈ K.imageAlgebra R B ⊓ K.typedAlgebra L) :
    K.algebraExpectation R B x = x := by
  rw [imageAlgebra_inf_typedAlgebra] at hx
  exact (K.toAlgebraEnd_eq_iff (T' := 1)).2
    (fun _ hg => K.classExpectation_eq_self_of_covering hL hg) x hx

/-- **Theorem 5.14(1) on `Λ(𝕂)`** (ALG-053): under (C2) and (R), `E_{B,R}` fixes `Img ∩ Λ_L`
exactly when `L` is in the covering regime for `B` and `R`. -/
theorem algebraExpectation_eq_self_iff (h2 : K.Natural) (hR : K.Realised) {L R : Set Ty}
    {B : Set Sym} :
    (∀ x ∈ K.imageAlgebra R B ⊓ K.typedAlgebra L, K.algebraExpectation R B x = x) ↔
      K.Covering L B R := by
  rw [imageAlgebra_inf_typedAlgebra]
  exact (K.toAlgebraEnd_eq_iff (T' := 1)).trans (K.classExpectation_eq_self_iff h2 hR)

/-! ## (2) on the configuration algebra -/

/-- Under (C2), `E_{B,R}` on `Λ(𝕂)` is induced by `E_{B,R}` on formal combinations of
configurations. -/
theorem algebraExpectation_toClassAlgebra_expectation (h2 : K.Natural) (R : Set Ty)
    (B : Set Sym) (w : Conf →₀ k) :
    K.algebraExpectation R B (K.toClassAlgebra w) =
      K.toClassAlgebra (K.expectation R (B.indicator 1) B w) := by
  rw [K.algebraExpectation_toClassAlgebra h2, expectation_indicator, mul_apply_eq_comp]

variable [Infinite Pos]

/-- On `Λ(𝕂)` a module law `T(x y) = T(x) y` is bilinear: it holds for all `x` supported in `t`
and `y` supported in `s` once it holds for the classes in `t` and in `s`. -/
theorem algebra_module_law_of_single {T : Module.End k K.ClassAlgebra}
    {s t : Set K.Classes}
    (h : ∀ c ∈ t, ∀ d ∈ s, T (MonoidAlgebra.single c 1 * MonoidAlgebra.single d 1) =
      T (MonoidAlgebra.single c 1) * MonoidAlgebra.single d 1)
    {x y : K.ClassAlgebra} (hx : x ∈ K.supportedAlgebra t) (hy : y ∈ K.supportedAlgebra s) :
    T (x * y) = T x * y := by
  rw [supportedAlgebra, MonoidAlgebra.supported_eq_span_single] at hx hy
  induction hx using Submodule.span_induction with
  | mem x' hx' =>
    obtain ⟨c, hc, rfl⟩ := hx'
    induction hy using Submodule.span_induction with
    | mem y' hy' =>
      obtain ⟨d, hd, rfl⟩ := hy'
      exact h c hc d hd
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add y₁ y₂ _ _ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, mul_add]
    | smul a y' _ h' => rw [mul_smul_comm, map_smul, h', mul_smul_comm]
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add x₁ x₂ _ _ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]
  | smul a x' _ h' => rw [smul_mul_assoc, map_smul, h', map_smul, smul_mul_assoc]

/-- On two classes, the module law for `E_{B,R}` is the module law on representatives on disjoint
positions. -/
theorem algebraExpectation_single_mul_single (h2 : K.Natural) {R : Set Ty} {B : Set Sym}
    {C D : Conf} (hd : Disjoint (K.positions C) (K.positions D))
    (h : K.expectation R (B.indicator 1) B (K.mulRight D (Finsupp.single C 1)) =
      K.mulRight D (K.expectation R (B.indicator 1) B (Finsupp.single C 1))) :
    K.algebraExpectation R B
        (MonoidAlgebra.single (K.classOf C) 1 * MonoidAlgebra.single (K.classOf D) 1) =
      K.algebraExpectation R B (MonoidAlgebra.single (K.classOf C) 1) *
        MonoidAlgebra.single (K.classOf D) 1 := by
  have hsupp : ∀ D' ∈ (K.expectation R (B.indicator 1) B (Finsupp.single C 1)).support,
      Disjoint (K.positions D') (K.positions D) := fun D' hD' =>
    Finset.disjoint_of_subset_left
      (K.expectation_mem_supported_positions R (B.indicator 1) B C hD') hd
  rw [MonoidAlgebra.single_mul_single, one_mul, K.classOf_mul_classOf hd,
    ← toClassAlgebra_single, ← toClassAlgebra_single, K.algebraExpectation_toClassAlgebra_expectation h2,
    K.algebraExpectation_toClassAlgebra_expectation h2, ← mulRight_single, h, mulRight,
    Finsupp.lmapDomain_apply, K.toClassAlgebra_mapDomain_mul hsupp]

/-- **Theorem 5.14(2), first sufficiency, on `Λ(𝕂)`** (ALG-053): under (C2) and (C3), with
infinitely many positions, `E_{B,R}[x y] = E_{B,R}[x] y` for every `x ∈ Λ(𝕂)` and every
`y ∈ Λ(𝕂)` with no position on `B`. -/
theorem algebraExpectation_mul_of_noPositionOn (h2 : K.Natural) (h3 : K.Local) {R : Set Ty}
    {B : Set Sym} (x : K.ClassAlgebra) {y : K.ClassAlgebra} (hy : y ∈ K.noPositionAlgebra B) :
    K.algebraExpectation R B (x * y) = K.algebraExpectation R B x * y := by
  refine K.algebra_module_law_of_single (t := Set.univ) (fun c _ d hd => ?_)
    (fun _ _ => Set.mem_univ _) hy
  obtain ⟨D, hdisj, rfl⟩ := K.exists_classOf_eq (K.rep c) d
  have hD : K.NoPositionOn B D :=
    (K.rep_classOf_iff (fun π C => K.noPositionOn_smul_iff π C) D).1 hd
  rw [← K.classOf_rep c]
  exact K.algebraExpectation_single_mul_single h2 hdisj
    (K.expectation_mulRight_of_noPositionOn h3 hD (Finsupp.single_mem_supported k 1 hdisj))

/-- **Theorem 5.14(2), second sufficiency, on `Λ(𝕂)`** (ALG-053): under (C1), (C2) and (C3), with
infinitely many positions, if `L` is in the full regime for `B` and `R`, then
`E_{B,R}[x y] = E_{B,R}[x] y` for every `x ∈ Λ_L` and every `y ∈ Img ∩ Λ_L`. -/
theorem algebraExpectation_mul_of_full (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local)
    {L R : Set Ty} {B : Set Sym} (hL : K.Full L B R) {x y : K.ClassAlgebra}
    (hx : x ∈ K.typedAlgebra L) (hy : y ∈ K.imageAlgebra R B ⊓ K.typedAlgebra L) :
    K.algebraExpectation R B (x * y) = K.algebraExpectation R B x * y := by
  rw [imageAlgebra_inf_typedAlgebra] at hy
  refine K.algebra_module_law_of_single (fun c hc d hd => ?_) hx hy
  obtain ⟨D, hdisj, rfl⟩ := K.exists_classOf_eq (K.rep c) d
  have hDk : K.Kept R B D := (K.rep_classOf_iff (fun π C => K.kept_smul_iff π C) D).1 hd.1
  have hDL : K.TypesIn L D := (K.rep_classOf_iff (fun π C => K.typesIn_smul_iff π C) D).1 hd.2
  rw [← K.classOf_rep c]
  exact K.algebraExpectation_single_mul_single h2 hdisj
    (K.expectation_mulRight_of_full h1 h3 hL hDk hDL (Finsupp.single_mem_supported k 1 ⟨hdisj, hc⟩))

/-- **Theorem 5.14(2), necessity, on `Λ(𝕂)`** (ALG-053): under (C2), with infinitely many
positions, if products are realised and `E_{B,R}[x y] = E_{B,R}[x] y` for every `x ∈ Λ_L` and
every `y ∈ Img ∩ Λ_L`, then `L` is in the full regime for `B` and `R`. -/
theorem full_of_algebraExpectation_mul (h2 : K.Natural) (hprod : K.ProductsRealised)
    {L R : Set Ty} {B : Set Sym}
    (h : ∀ x ∈ K.typedAlgebra L, ∀ y ∈ K.imageAlgebra R B ⊓ K.typedAlgebra L,
      K.algebraExpectation R B (x * y) = K.algebraExpectation R B x * y) :
    K.Full L B R := by
  refine K.full_of_toOrbits_expectation_mul hprod fun F G hd hF hGk hGL => ?_
  have hx : MonoidAlgebra.single (K.classOf F) (1 : k) ∈ K.typedAlgebra L :=
    K.single_mem_supportedAlgebra
      ((K.rep_classOf_iff (fun π C => K.typesIn_smul_iff π C) F).2 hF) 1
  have hy : MonoidAlgebra.single (K.classOf G) (1 : k) ∈ K.imageAlgebra R B ⊓ K.typedAlgebra L := by
    rw [imageAlgebra_inf_typedAlgebra]
    refine K.single_mem_supportedAlgebra ?_ 1
    exact ⟨(K.rep_classOf_iff (fun π C => K.kept_smul_iff π C) G).2 hGk,
      (K.rep_classOf_iff (fun π C => K.typesIn_smul_iff π C) G).2 hGL⟩
  have hsupp : ∀ D' ∈ (K.expectation R (B.indicator 1) B (Finsupp.single F 1)).support,
      Disjoint (K.positions D') (K.positions G) := fun D' hD' =>
    Finset.disjoint_of_subset_left
      (K.expectation_mem_supported_positions R (B.indicator 1) B F hD') hd
  have h' := h _ hx _ hy
  rw [MonoidAlgebra.single_mul_single, one_mul, K.classOf_mul_classOf hd,
    ← toClassAlgebra_single, ← toClassAlgebra_single,
    K.algebraExpectation_toClassAlgebra_expectation h2,
    K.algebraExpectation_toClassAlgebra_expectation h2,
    ← K.toClassAlgebra_mapDomain_mul hsupp] at h'
  rw [mulRight, Finsupp.lmapDomain_apply]
  exact congrArg MonoidAlgebra.coeff h'

/-- **Theorem 5.14(2) on `Λ(𝕂)`** (ALG-053), *the module law*: in a linear contraction system that
satisfies (C1), (C2) and (C3) and whose products are realised, with infinitely many positions,
`E_{B,R}[x y] = E_{B,R}[x] y` for every `x ∈ Λ_L` and every `y ∈ Img ∩ Λ_L` exactly when `L` is in
the full regime for `B` and `R`. -/
theorem algebraExpectation_module_law_iff (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local)
    (hprod : K.ProductsRealised) {L R : Set Ty} {B : Set Sym} :
    (∀ x ∈ K.typedAlgebra L, ∀ y ∈ K.imageAlgebra R B ⊓ K.typedAlgebra L,
      K.algebraExpectation R B (x * y) = K.algebraExpectation R B x * y) ↔
      K.Full L B R :=
  ⟨K.full_of_algebraExpectation_mul h2 hprod,
    fun hL _ hx _ hy => K.algebraExpectation_mul_of_full h1 h2 h3 hL hx hy⟩

/-! ## Theorem 5.14 on the series -/

/-- **Theorem 5.14(1), image** (Paper II at main 0e8f3800, ALG-053): in a linear contraction system,
with infinitely many positions, `E_{B,R}[F] ∈ Img[[z]]` for every series `F`. -/
theorem coefficientwise_algebraExpectation_mem_image (R : Set Ty) (B : Set Sym)
    (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.algebraExpectation R B) F ∈ seriesIn (K.imageAlgebra R B) := fun n => by
  rw [coeff_coefficientwise]
  exact K.algebraExpectation_mem_imageAlgebra R B _

/-- **Theorem 5.14(1), sufficiency** (Paper II at main 0e8f3800, ALG-053): with infinitely many
positions, if `L` is in the covering regime for `B` and `R`, then `E_{B,R}[G] = G` for every
`G ∈ (Img ∩ Λ_L)[[z]]`. -/
theorem coefficientwise_algebraExpectation_eq_self_of_covering {L R : Set Ty} {B : Set Sym}
    (hL : K.Covering L B R) {G : PowerSeries K.ClassAlgebra}
    (hG : G ∈ seriesIn (K.imageAlgebra R B ⊓ K.typedAlgebra L)) :
    coefficientwise (K.algebraExpectation R B) G = G := by
  have h := (coefficientwise_eq_iff (T := K.algebraExpectation R B) (T' := 1)).2
    (fun _ hx => K.algebraExpectation_eq_self_of_covering hL hx) G hG
  rwa [coefficientwise_one] at h

/-- **Theorem 5.14(1)** (Paper II at main 0e8f3800, ALG-053), *exact conditions, image*: in a
linear contraction system that satisfies (C2) and (R), with infinitely many positions,
`E_{B,R}[G] = G` for every `G ∈ (Img ∩ Λ_L)[[z]]` exactly when `L` is in the covering regime for
`B` and `R`. -/
theorem coefficientwise_algebraExpectation_eq_self_iff (h2 : K.Natural) (hR : K.Realised)
    {L R : Set Ty} {B : Set Sym} :
    (∀ G ∈ seriesIn (K.imageAlgebra R B ⊓ K.typedAlgebra L),
      coefficientwise (K.algebraExpectation R B) G = G) ↔ K.Covering L B R := by
  refine ⟨fun h => (K.algebraExpectation_eq_self_iff h2 hR).1 fun x hx => ?_,
    fun hL _ hG => K.coefficientwise_algebraExpectation_eq_self_of_covering hL hG⟩
  have h0 := congrArg (coeff 0) (h (C x) (C_mem_seriesIn hx))
  rwa [coefficientwise_C, coeff_zero_C, coeff_zero_C] at h0

/-- **Theorem 5.14(2), first sufficiency** (Paper II at main 0e8f3800, ALG-053): in a linear
contraction system that satisfies (C2) and (C3), with infinitely many positions,
`E_{B,R}[F G] = E_{B,R}[F] G` for every series `F` and every series `G` with no position on `B`. -/
theorem coefficientwise_algebraExpectation_mul_of_noPositionOn (h2 : K.Natural) (h3 : K.Local)
    {R : Set Ty} {B : Set Sym} (F : PowerSeries K.ClassAlgebra) {G : PowerSeries K.ClassAlgebra}
    (hG : G ∈ seriesIn (K.noPositionAlgebra B)) :
    coefficientwise (K.algebraExpectation R B) (F * G) =
      coefficientwise (K.algebraExpectation R B) F * G :=
  (coefficientwise_mul_eq_iff (V := ⊤)).2
    (fun x _ _ hy => K.algebraExpectation_mul_of_noPositionOn h2 h3 x hy) F
    (fun _ => Submodule.mem_top) G hG

/-- **Theorem 5.14(2), second sufficiency** (Paper II at main 0e8f3800, ALG-053): in a linear
contraction system that satisfies (C1), (C2) and (C3), with infinitely many positions, if `L` is in
the full regime for `B` and `R`, then `E_{B,R}[F G] = E_{B,R}[F] G` for every `F ∈ Λ_L[[z]]` and
every `G ∈ (Img ∩ Λ_L)[[z]]`. -/
theorem coefficientwise_algebraExpectation_mul_of_full (h1 : K.TypesKept) (h2 : K.Natural)
    (h3 : K.Local) {L R : Set Ty} {B : Set Sym} (hL : K.Full L B R)
    {F G : PowerSeries K.ClassAlgebra} (hF : F ∈ seriesIn (K.typedAlgebra L))
    (hG : G ∈ seriesIn (K.imageAlgebra R B ⊓ K.typedAlgebra L)) :
    coefficientwise (K.algebraExpectation R B) (F * G) =
      coefficientwise (K.algebraExpectation R B) F * G :=
  coefficientwise_mul_eq_iff.2 (fun _ hx _ hy => K.algebraExpectation_mul_of_full h1 h2 h3 hL hx hy)
    F hF G hG

/-- **Theorem 5.14(2)** (Paper II at main 0e8f3800, ALG-053), *the module law*: in a linear
contraction system that satisfies (C1), (C2) and (C3) and whose products are realised, with
infinitely many positions, `E_{B,R}[F G] = E_{B,R}[F] G` for every `F ∈ Λ_L[[z]]` and every
`G ∈ (Img ∩ Λ_L)[[z]]` exactly when `L` is in the full regime for `B` and `R`. -/
theorem coefficientwise_algebraExpectation_module_law_iff (h1 : K.TypesKept) (h2 : K.Natural)
    (h3 : K.Local) (hprod : K.ProductsRealised) {L R : Set Ty} {B : Set Sym} :
    (∀ F ∈ seriesIn (K.typedAlgebra L), ∀ G ∈ seriesIn (K.imageAlgebra R B ⊓ K.typedAlgebra L),
      coefficientwise (K.algebraExpectation R B) (F * G) =
        coefficientwise (K.algebraExpectation R B) F * G) ↔
      K.Full L B R :=
  coefficientwise_mul_eq_iff.trans (K.algebraExpectation_module_law_iff h1 h2 h3 hprod)

end LinearContractionSystem

end Contraction
