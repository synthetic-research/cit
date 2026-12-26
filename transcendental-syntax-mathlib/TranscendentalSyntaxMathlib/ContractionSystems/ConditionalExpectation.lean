import TranscendentalSyntaxMathlib.ContractionSystems.ContractionFlow
import TranscendentalSyntaxMathlib.ContractionSystems.ModuleLawSeries
import TranscendentalSyntaxMathlib.ContractionSystems.StagingLaws

/-!
# Completeness is a conditional expectation

Paper II (Algebra) at main 57d4c6bb, in a linear contraction system (Definition 3.1, ALG-013), on
its configuration algebra `Λ(𝕂)` and its series, with infinitely many positions: the parts of
Proposition 2.11(1), *Projections are homomorphisms* (ALG-012), that speak of the image and of
`Λ_L`, and Corollary 5.15, *Completeness is a conditional expectation* (ALG-054), under
completeness on the executed symbols, `𝕋_B ⊆ R`: every type on `B` is required.

* Proposition 2.11(1): `cp_{B,R}` is an algebra homomorphism by construction (`classProject`),
  idempotent with `cp_{B,R} cp_{B',R} = cp_{B ∪ B',R}` (`classProject_classProject`,
  `classProject_comp_classProject`). Here: it maps `Λ(𝕂)` onto `Img_{B,R}`, which is therefore a
  subalgebra, the range of an algebra homomorphism (`classProject_mem_imageAlgebra`,
  `classProject_eq_self`, `range_classProject`), and it maps every span of classes into itself,
  so `Λ_L` into itself for every set of types `L` (`classProject_mem_supportedAlgebra`,
  `classProject_mem_typedAlgebra`). Under (C1) and (C2), `e^{D_B}` maps `Λ_L` into itself too
  (`locExp_classContraction_mem_typedAlgebra`): it is `E_{B,∅}`.
* Completeness on `B`: every set of types is in the full regime for `B`
  (`full_of_typesOn_subset`), and `Img_{B,R}` is spanned by the classes with no position on `B`
  (`imageAlgebra_eq_noPositionAlgebra`); the classes with no position on `B` are kept for every
  `R` (`noPositionAlgebra_le_imageAlgebra`). `Λ_L` for the set of all types is `Λ(𝕂)`
  (`typedAlgebra_univ`).
* Corollary 5.15(1): `E_{B,R}[G] = G` for every series `G` with no position on `B`, for every `R`
  (`coefficientwise_algebraExpectation_eq_self_of_noPositionOn`), and under completeness on `B`,
  `E_{B,R}[F]` has no position on `B` (`coefficientwise_algebraExpectation_mem_noPositionAlgebra`).
  Corollary 5.15(2), for every `R`, under (C2) and (C3), is
  `coefficientwise_algebraExpectation_mul_of_noPositionOn` (`ModuleLawSeries.lean`).
  Corollary 5.15(3): under (C1), (C2) and (C4), and completeness on `B ∩ B'`,
  `E_{B',R} E_{B,R} = E_{B ∪ B',R}` on every series
  (`coefficientwise_algebraExpectation_tower_of_typesOn_subset`).

The labelled form, in stellar resolution, is
`Lists/ConfigurationAlgebra/LabelledSemilatticeAction.lean`.

The package declarations used are `LinearContractionSystem` with `TypesKept`, `Natural` and `Staged`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `typesOn`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `Full` and
`Full.covering` (`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`); `classOf`,
`classOf_rep`, `rep`, `Classes` and `ClassAlgebra`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `algebraExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/RequiredPositionSeries.lean`);
`algebraExpectation_eq`, `classProject`, `classProject_single` and `kept_rep_classOf_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionFlow.lean`); `classContraction`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionOrderTwo.lean`); `algebraExpectationAt`,
`algebraExpectationAt_indicator`, `algebraExpectationAt_mem_typedAlgebra`, `seriesIn`,
`supportedAlgebra`, `mem_supportedAlgebra`, `single_mem_supportedAlgebra`, `typedAlgebra` and
`imageAlgebra` (`TranscendentalSyntaxMathlib/ContractionSystems/ClassSeries.lean`);
`noPositionAlgebra`, `coefficientwise_algebraExpectation_mem_image` and
`coefficientwise_algebraExpectation_eq_self_of_covering`
(`TranscendentalSyntaxMathlib/ContractionSystems/ModuleLawSeries.lean`);
`coefficientwise_algebraExpectation_tower`
(`TranscendentalSyntaxMathlib/ContractionSystems/StagingLaws.lean`); and
`MultiplicityOperators.coefficientwise`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`). From
`TranscendentalSyntaxMathlib/Algebra/`: `locExp` (`Exponential.lean`). The list gives the package
declarations that the code writes; the module's terms also contain others, which are not listed:
instances, fields and constructors that Lean fills in, and declarations in the statements of those
listed or in the definitions that Lean unfolds. No core declaration is used.
-/

namespace Contraction

open PowerSeries MultiplicityOperators

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## Proposition 2.11(1): the requirement projection onto its image -/

section Projection

variable [Infinite Pos]

/-- `cp_{B,R}` takes its values in `Img_{B,R}` (Proposition 2.11(1), Paper II at main 57d4c6bb,
ALG-012). No axiom is used. -/
theorem classProject_mem_imageAlgebra (R : Set Ty) (B : Set Sym) (x : K.ClassAlgebra) :
    K.classProject R B x ∈ K.imageAlgebra R B := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single c a =>
    obtain ⟨C, rfl⟩ : ∃ C, K.classOf C = c := ⟨K.rep c, K.classOf_rep c⟩
    rw [classProject_single]
    split_ifs with h
    · exact K.single_mem_supportedAlgebra ((K.kept_rep_classOf_iff C).2 h) a
    · exact Submodule.zero_mem _

/-- `cp_{B,R}` fixes `Img_{B,R}` (Proposition 2.11(1), ALG-012). No axiom is used. -/
theorem classProject_eq_self {R : Set Ty} {B : Set Sym} {x : K.ClassAlgebra}
    (hx : x ∈ K.imageAlgebra R B) : K.classProject R B x = x := by
  rw [imageAlgebra, supportedAlgebra, MonoidAlgebra.supported_eq_span_single] at hx
  refine LinearMap.eqOn_span' (f := (K.classProject R B).toLinearMap) (g := LinearMap.id) ?_ hx
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨C, rfl⟩ : ∃ C, K.classOf C = c := ⟨K.rep c, K.classOf_rep c⟩
  rw [AlgHom.toLinearMap_apply, LinearMap.id_apply, classProject_single,
    ite_eq_left ((K.kept_rep_classOf_iff C).1 hc)]

/-- **Proposition 2.11(1), the image** (Paper II at main 57d4c6bb, ALG-012): `cp_{B,R}` maps
`Λ(𝕂)` onto `Img_{B,R}`, which is therefore a subalgebra: the range of the algebra homomorphism
`cp_{B,R}`. No axiom is used. -/
theorem range_classProject (R : Set Ty) (B : Set Sym) :
    Subalgebra.toSubmodule (K.classProject R B).range = K.imageAlgebra R B := by
  ext x
  rw [Subalgebra.mem_toSubmodule, AlgHom.mem_range]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ K.classProject_mem_imageAlgebra R B y,
    fun hx => ⟨x, K.classProject_eq_self hx⟩⟩

/-- `cp_{B,R}` maps the span of every set of classes into itself: it keeps or removes each class.
No axiom is used. -/
theorem classProject_mem_supportedAlgebra (R : Set Ty) (B : Set Sym) {s : Set K.Classes}
    {x : K.ClassAlgebra} (hx : x ∈ K.supportedAlgebra s) :
    K.classProject R B x ∈ K.supportedAlgebra s := by
  rw [supportedAlgebra, MonoidAlgebra.supported_eq_span_single] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, hc, rfl⟩ := hy
    obtain ⟨C, rfl⟩ : ∃ C, K.classOf C = c := ⟨K.rep c, K.classOf_rep c⟩
    rw [classProject_single]
    split_ifs
    · exact Submodule.subset_span ⟨_, hc, rfl⟩
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y y' _ _ hy hy' => rw [map_add]; exact Submodule.add_mem _ hy hy'
  | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ a hy

/-- **Proposition 2.11(1), labels** (Paper II at main 57d4c6bb, ALG-012): `cp_{B,R}` maps `Λ_L`
into itself for every set of types `L`. No axiom is used. -/
theorem classProject_mem_typedAlgebra (R : Set Ty) (B : Set Sym) {L : Set Ty} {x : K.ClassAlgebra}
    (hx : x ∈ K.typedAlgebra L) : K.classProject R B x ∈ K.typedAlgebra L :=
  K.classProject_mem_supportedAlgebra R B hx

/-- Under (C1) and (C2), `e^{D_B}` maps `Λ_L` into itself for every set of types `L`: it is
`E_{B,∅}`, which maps `Λ_L` into itself under (C1), since no position is required relative to the
empty set of types. -/
theorem locExp_classContraction_mem_typedAlgebra (h1 : K.TypesKept) (h2 : K.Natural)
    (B : Set Sym) {L : Set Ty} {x : K.ClassAlgebra} (hx : x ∈ K.typedAlgebra L) :
    locExp (K.classContraction B) x ∈ K.typedAlgebra L := by
  have h := K.algebraExpectationAt_mem_typedAlgebra h1 ∅ (B.indicator 1) B hx
  rw [algebraExpectationAt_indicator, K.algebraExpectation_eq h2, mul_apply_eq_comp,
    AlgHom.toLinearMap_apply, K.classProject_eq_self] at h
  · exact h
  · rw [imageAlgebra, mem_supportedAlgebra, Finsupp.mem_supported]
    exact fun _ _ _ _ hp => hp.1

end Projection

/-! ## Completeness on the executed symbols -/

variable {K}

/-- Under completeness on `B`, `𝕋_B ⊆ R`, every set of types is in the full regime for `B`: an
edge of `G_B` has its ends on `B`. -/
theorem full_of_typesOn_subset {R : Set Ty} {B : Set Sym} (hR : K.typesOn B ⊆ R) (L : Set Ty) :
    K.Full L B R :=
  fun _ _ _ _ he => hR he.2

variable (K)

/-- The classes with no position on `B` are kept by `cp_{B,R}`, for every `R`. -/
theorem noPositionAlgebra_le_imageAlgebra (R : Set Ty) (B : Set Sym) :
    K.noPositionAlgebra B ≤ K.imageAlgebra R B := by
  intro x hx
  rw [noPositionAlgebra, mem_supportedAlgebra, Finsupp.mem_supported] at hx
  rw [imageAlgebra, mem_supportedAlgebra, Finsupp.mem_supported]
  exact fun c hc p hp hreq => hx hc p hp hreq.2

/-- **Under completeness on `B`, `Img_{B,R}` is spanned by the classes with no position on `B`**
(the proof of Corollary 5.15, Paper II at main 57d4c6bb, ALG-054). -/
theorem imageAlgebra_eq_noPositionAlgebra {R : Set Ty} {B : Set Sym} (hR : K.typesOn B ⊆ R) :
    K.imageAlgebra R B = K.noPositionAlgebra B := by
  refine le_antisymm (fun x hx => ?_) (K.noPositionAlgebra_le_imageAlgebra R B)
  rw [imageAlgebra, mem_supportedAlgebra, Finsupp.mem_supported] at hx
  rw [noPositionAlgebra, mem_supportedAlgebra, Finsupp.mem_supported]
  exact fun c hc p hp hB => hx hc p hp ⟨hR hB, hB⟩

/-- `Λ_L` for the set of all types is `Λ(𝕂)`. -/
theorem typedAlgebra_univ : K.typedAlgebra Set.univ = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [typedAlgebra, mem_supportedAlgebra, Finsupp.mem_supported]
  exact fun _ _ _ _ => Set.mem_univ _

/-! ## Corollary 5.15 -/

variable [Infinite Pos]

/-- Every series lies in `Λ_L[[z]]` for the set of all types `L`. -/
theorem mem_seriesIn_typedAlgebra_univ (F : PowerSeries K.ClassAlgebra) :
    F ∈ seriesIn (K.typedAlgebra Set.univ) := fun _ => by
  rw [typedAlgebra_univ]
  exact Submodule.mem_top

/-- **Corollary 5.15(1), first part** (Paper II at main 57d4c6bb, ALG-054): with infinitely many
positions, `E_{B,R}[G] = G` for every series `G` with no position on `B`, for every requirement set
`R`: no pair lies on `B`, and no position is required there. No axiom is used. -/
theorem coefficientwise_algebraExpectation_eq_self_of_noPositionOn (R : Set Ty) {B : Set Sym}
    {G : PowerSeries K.ClassAlgebra} (hG : G ∈ seriesIn (K.noPositionAlgebra B)) :
    coefficientwise (K.algebraExpectation R B) G = G :=
  K.coefficientwise_algebraExpectation_eq_self_of_covering (L := {a | a ∉ K.typesOn B})
    (fun _ _ ha _ he => absurd he.2 ha)
    (fun n => ⟨K.noPositionAlgebra_le_imageAlgebra R B (hG n), hG n⟩)

/-- **Corollary 5.15(1), second part** (Paper II at main 57d4c6bb, ALG-054): with infinitely many
positions, under completeness on `B`, `E_{B,R}[F] ∈ Img_{B,R}[[z]]` has no position on `B`, for
every series `F`. No axiom is used. -/
theorem coefficientwise_algebraExpectation_mem_noPositionAlgebra {R : Set Ty} {B : Set Sym}
    (hR : K.typesOn B ⊆ R) (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.algebraExpectation R B) F ∈ seriesIn (K.noPositionAlgebra B) := by
  rw [← K.imageAlgebra_eq_noPositionAlgebra hR]
  exact K.coefficientwise_algebraExpectation_mem_image R B F

/-- **Corollary 5.15(3)** (Paper II at main 57d4c6bb, ALG-054), *the tower under completeness*: in
a linear contraction system that satisfies (C1), (C2) and (C4), over a field of characteristic
`0`, with infinitely many positions, if every type on `B ∩ B'` is required, then
`E_{B',R} E_{B,R} = E_{B ∪ B',R}` on every series: the set of all types is in the covering regime
for `B ∩ B'`. -/
theorem coefficientwise_algebraExpectation_tower_of_typesOn_subset [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) {R : Set Ty} {B B' : Set Sym} (hR : K.typesOn (B ∩ B') ⊆ R)
    (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.algebraExpectation R B') (coefficientwise (K.algebraExpectation R B) F) =
      coefficientwise (K.algebraExpectation R (B ∪ B')) F :=
  K.coefficientwise_algebraExpectation_tower h1 h2 h4 (full_of_typesOn_subset hR Set.univ).covering
    (K.mem_seriesIn_typedAlgebra_univ F)

end LinearContractionSystem

end Contraction
