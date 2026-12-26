import TranscendentalSyntaxMathlib.Algebra.GroupoidSums
import TranscendentalSyntaxMathlib.ContractionSystems.SelectionLaw
import TranscendentalSyntaxMathlib.ContractionSystems.SeriesLaws
import TranscendentalSyntaxMathlib.ContractionSystems.StagingCounts

/-!
# Weighted staging

Paper II (Algebra) at main 83b00627, Theorem 5.24, *Weighted staging* (ALG-063), for a linear
contraction system that satisfies (C1)–(C4), with infinitely many positions, over a field of
characteristic `0`: the identity that its proof reads through Theorem 4.9 (ALG-033) on the series
of the class algebra `Λ(𝕂)`, and the theorem for programmes on their series, with the parts of
Sections 2, 4 and 5 that the proof uses. These statements read the same at main 556a49f3.

* `algebraExecution_algebraExecution_add_of_twoRequirements`: for series `S` and `T` in
  `zΛ_L[[z]]`, with `T` on no position on `A`, and requirement sets `R₁` and `R₂` with
  (a) `R₁ ∩ 𝕋_A ∩ L ⊆ R₂` and `R₂ ∩ 𝕋_{A∖B} ∩ L ⊆ R₁`, and (b) `L` in the covering regime for
  `A ∩ B` and `R₁`, `log E_{B,R₂}[e^{log E_{A,R₁}[e^S] + T}] = log E_{A ∪ B,R₂}[e^{S + T}]`. By the
  module law, Theorem 5.14(2) (ALG-053), `E_{A,R₁}[e^S] e^T = E_{A,R₁}[e^{S + T}]`, and
  Corollary 5.10 (ALG-341) turns `E_{B,R₂} E_{A,R₁}` into `E_{A ∪ B,R₂}` on `Λ_L[[z]]`.
* `algebraExecution_algebraExecution_of_twoRequirements`: the case `T = 0`, without (C3).
* `presented`: `Req(O)`, the requirement that a set of types `O` presents, the types with a partner
  in `O` (Section 2.4, after Definition 2.10, ALG-011), with `presented_mono` and
  `presented_union`. **Lemma 5.3** (ALG-044), in every linear contraction system, stellar
  resolution included: (1) if `Req(L) ⊆ R`, then `L` is in the full regime for every `B`
  (`full_of_presented_subset`); (2) `L` is in the full regime for `B` and `R` exactly when
  `Req_B(L) ∩ L ⊆ R` (`full_iff_presented_inter_subset`), that is, when adding `Req(L)` to `R`
  changes no requirement on `B` of a type in `L` (`full_iff_union_presented_inter_eq`).
* The conditions of Corollary 5.10 in the proof of Theorem 5.24, for `L = L_X ∪ L_Y`, `R₁ = R_X`
  and `R₂ = R_X ∪ R_Y`: (P1) and the representation invariant `Req(L_X) ⊆ R_X` put `L` in the full
  regime for `A` and `R_X` (`full_union_of_disjoint`), which gives (b)
  (`covering_union_of_disjoint`); (P1) and (P2) give (a) (`twoRequirements_union_of_privacy`).
* Groupoids over `R_k`: their labels (`GroupoidOver.labels`); the sum `X + X'`, the disjoint union
  of `Algebra/GroupoidSums.lean` (`GroupoidOver.sum`), with `labels(X + X') = labels(X) ∪
  labels(X')` (`GroupoidOver.labels_sum`), finite in each degree when `X` and `X'` are
  (`GroupoidOver.FiniteInEachDegree.sum`), and then `μ(X + X') = μ(X) + μ(X')`
  (`GroupoidOver.series_sum`); and a series whose configurations have their types in `L` lies in
  `Λ_L[[z]]` (`GroupoidOver.series_mem_seriesIn_typedAlgebra`).
* `Programme` (Definition 4.6, ALG-030, over `R_k`): a groupoid over `R_k` with degrees at least
  `1`, a requirement `Req(X)` and the representation invariant `Req(labels(X)) ⊆ Req(X)`.
  `Programme.sum`: the sum `X + Y`, with `Req(X + Y) = Req(X) ∪ Req(Y)`
  (`Programme.requirement_sum`). `Programme.Private` (Definition 5.23, ALG-062): (P1) and (P2) on
  `Y` relative to `X` and `A`.
* `Programme.algebraExecution_algebraExecution_sum`: **Theorem 5.24 for programmes, on their
  series**: for programmes `X` and `Y` finite in each degree, `Y` with (P1) and (P2) relative to `X`
  and `A`, and `R = Req(X + Y)`,
  `log E_{B,R}[e^{log E_{A,Req(X)}[e^{μ(X)}] + μ(Y)}] = log E_{A ∪ B,R}[e^{μ(X + Y)}]`.

The executions are not built here as programmes of a linear contraction system;
`ContractionSystems/Executions.lean` builds them and proves the theorem for them
(`Programme.series_execution_sum_execution`). With `X_A` a programme finite in each degree, so
that `μ(X_A + Y) = μ(X_A) + μ(Y)`, Theorem 4.9 for `X_A`, `(X_A + Y)_B` and `(X + Y)_{A ∪ B}`,
`μ(Z_C) = log E_{C,Req(Z)}[e^{μ(Z)}]`, and Definition 4.7 (ALG-031), `Req(Z_C) = Req(Z)`, the last
statement is `μ((X_A + Y)_B) = μ((X + Y)_{A ∪ B})`, and both sides have the requirement
`Req(X) ∪ Req(Y)`.

The package declarations used are `seriesExp`, `seriesExp_add`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`); `ValuedGroupoid.Keeps`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`); `GroupoidOver.sum`,
`ValuedGroupoid.series_eq_add_of_keeps` and `ValuedGroupoid.finiteInEachDegree_of_keeps`, with the
groupoid on a disjoint union (`TranscendentalSyntaxMathlib/Algebra/GroupoidSums.lean`);
`TypesKept`, `Natural`, `Local` and `Staged`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `typesOn`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `ClassAlgebra`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `IsEdge`, `IsEdge.symm`,
`Covering`, `Full`, `Full.mono`, `Full.covering`, `TypesIn` and `typesIn_smul_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`); `seriesIn`,
`mem_seriesIn`, `typedAlgebra`, `single_mem_supportedAlgebra` and `rep_classOf_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassSeries.lean`); `NoPositionOn`
(`TranscendentalSyntaxMathlib/ContractionSystems/ModuleLaw.lean`); `noPositionAlgebra` and
`coefficientwise_algebraExpectation_mul_of_noPositionOn`
(`TranscendentalSyntaxMathlib/ContractionSystems/ModuleLawSeries.lean`); `eq_of_seriesExp_eq`,
`noPositionAlgebra_eq_typedAlgebra`, `one_mem_typedAlgebra`, `mul_mem_typedAlgebra`,
`seriesExp_mem_seriesIn`, `algebraExecution`, `seriesExp_algebraExecution` and
`constantCoeff_algebraExecution` (`TranscendentalSyntaxMathlib/ContractionSystems/SeriesLaws.lean`);
`coefficientwise_algebraExpectation_comp_eq_of`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectionLaw.lean`); `GroupoidOver` with `config`,
`toValued`, `series`, `coeff_series` and `FiniteInEachDegree`
(`TranscendentalSyntaxMathlib/ContractionSystems/ConfigurationGroupoid.lean`); and
`GroupoidOver.constantCoeff_series`
(`TranscendentalSyntaxMathlib/ContractionSystems/StagingCounts.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v u' v'

namespace LinearContractionSystem

open PowerSeries

variable {k : Type*} [Field k] [CharZero k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [Infinite Pos] [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-- **Theorem 5.24 on the series, with two requirement sets** (Paper II at main 83b00627,
ALG-063): under (C1)–(C4), for series `S` and `T` of `zΛ_L[[z]]`, `T` with no position on `A`, and
requirement sets `R₁` and `R₂` with (a) `R₁ ∩ 𝕋_A ∩ L ⊆ R₂` and `R₂ ∩ 𝕋_{A∖B} ∩ L ⊆ R₁` and (b) `L`
in the covering regime for `A ∩ B` and `R₁`,
`log E_{B,R₂}[e^{log E_{A,R₁}[e^S] + T}] = log E_{A ∪ B,R₂}[e^{S + T}]`. -/
theorem algebraExecution_algebraExecution_add_of_twoRequirements (h1 : K.TypesKept)
    (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged) {L R₁ R₂ : Set Ty} {A B : Set Sym}
    (ha : R₁ ∩ K.typesOn A ∩ L ⊆ R₂ ∧ R₂ ∩ K.typesOn (A \ B) ∩ L ⊆ R₁)
    (hb : K.Covering L (A ∩ B) R₁) {S T : PowerSeries K.ClassAlgebra}
    (hS0 : constantCoeff S = 0) (hS : S ∈ seriesIn (K.typedAlgebra L))
    (hT0 : constantCoeff T = 0) (hTL : T ∈ seriesIn (K.typedAlgebra L))
    (hT : T ∈ seriesIn (K.noPositionAlgebra A)) :
    K.algebraExecution R₂ B (K.algebraExecution R₁ A S + T) =
      K.algebraExecution R₂ (A ∪ B) (S + T) := by
  have hST0 : constantCoeff (S + T) = 0 := by rw [map_add, hS0, hT0, add_zero]
  have hA0 := K.constantCoeff_algebraExecution h2 R₁ A hS0
  have hU0 : constantCoeff (K.algebraExecution R₁ A S + T) = 0 := by
    rw [map_add, hA0, hT0, add_zero]
  have hexpT : seriesExp T ∈ seriesIn (K.noPositionAlgebra A) := by
    rw [noPositionAlgebra_eq_typedAlgebra] at hT ⊢
    exact K.seriesExp_mem_seriesIn (K.one_mem_typedAlgebra _)
      (fun _ hx _ hy => K.mul_mem_typedAlgebra hx hy) hT0 hT
  have hexp : seriesExp (S + T) ∈ seriesIn (K.typedAlgebra L) :=
    K.seriesExp_mem_seriesIn (K.one_mem_typedAlgebra L)
      (fun _ hx _ hy => K.mul_mem_typedAlgebra hx hy) hST0 (Submodule.add_mem _ hS hTL)
  refine eq_of_seriesExp_eq (K.constantCoeff_algebraExecution h2 R₂ B hU0)
    (K.constantCoeff_algebraExecution h2 R₂ (A ∪ B) hST0) ?_
  rw [K.seriesExp_algebraExecution h2 R₂ B hU0, seriesExp_add hA0 hT0,
    K.seriesExp_algebraExecution h2 R₁ A hS0,
    ← K.coefficientwise_algebraExpectation_mul_of_noPositionOn h2 h3 _ hexpT,
    ← seriesExp_add hS0 hT0, K.coefficientwise_algebraExpectation_comp_eq_of h1 h2 h4 ha hb hexp,
    K.seriesExp_algebraExecution h2 R₂ (A ∪ B) hST0]

/-- **Staging with two requirement sets** (the case `T = 0`, Paper II at main 83b00627, ALG-063,
from Corollary 5.10, ALG-341): under (C1), (C2) and (C4), for `S ∈ zΛ_L[[z]]` and requirement sets
`R₁` and `R₂` with (a) and (b), `log E_{B,R₂}[e^{log E_{A,R₁}[e^S]}] = log E_{A ∪ B,R₂}[e^S]`. -/
theorem algebraExecution_algebraExecution_of_twoRequirements (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) {L R₁ R₂ : Set Ty} {A B : Set Sym}
    (ha : R₁ ∩ K.typesOn A ∩ L ⊆ R₂ ∧ R₂ ∩ K.typesOn (A \ B) ∩ L ⊆ R₁)
    (hb : K.Covering L (A ∩ B) R₁) {S : PowerSeries K.ClassAlgebra}
    (hS0 : constantCoeff S = 0) (hS : S ∈ seriesIn (K.typedAlgebra L)) :
    K.algebraExecution R₂ B (K.algebraExecution R₁ A S) = K.algebraExecution R₂ (A ∪ B) S := by
  have hA0 := K.constantCoeff_algebraExecution h2 R₁ A hS0
  have hexp : seriesExp S ∈ seriesIn (K.typedAlgebra L) :=
    K.seriesExp_mem_seriesIn (K.one_mem_typedAlgebra L)
      (fun _ hx _ hy => K.mul_mem_typedAlgebra hx hy) hS0 hS
  refine eq_of_seriesExp_eq (K.constantCoeff_algebraExecution h2 R₂ B hA0)
    (K.constantCoeff_algebraExecution h2 R₂ (A ∪ B) hS0) ?_
  rw [K.seriesExp_algebraExecution h2 R₂ B hA0, K.seriesExp_algebraExecution h2 R₁ A hS0,
    K.coefficientwise_algebraExpectation_comp_eq_of h1 h2 h4 ha hb hexp,
    K.seriesExp_algebraExecution h2 R₂ (A ∪ B) hS0]

end LinearContractionSystem

namespace LinearContractionSystem

open PowerSeries

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## The requirement that a set of types presents, and Lemma 5.3 -/

/-- `Req(O)`, the requirement that a set of types `O` *presents* (Paper II at main 556a49f3,
Section 2.4, after Definition 2.10, ALG-011): the types with a partner in `O`. In stellar
resolution, where the types are the labels and partners are complementary literals, these are the
literals with a partner in `O`. -/
def presented (O : Set Ty) : Set Ty := {a | ∃ b ∈ O, K.Compl a b}

variable {K}

theorem mem_presented {O : Set Ty} {a : Ty} : a ∈ K.presented O ↔ ∃ b ∈ O, K.Compl a b :=
  Iff.rfl

/-- More types present more. -/
theorem presented_mono {O O' : Set Ty} (h : O ⊆ O') : K.presented O ⊆ K.presented O' :=
  fun _ ⟨b, hb, hab⟩ => ⟨b, h hb, hab⟩

/-- A union presents the union, `Req(O ∪ O') = Req(O) ∪ Req(O')` (Section 2.4). -/
theorem presented_union (O O' : Set Ty) :
    K.presented (O ∪ O') = K.presented O ∪ K.presented O' := by
  ext a
  constructor
  · rintro ⟨b, hb | hb, hab⟩
    exacts [Or.inl ⟨b, hb, hab⟩, Or.inr ⟨b, hb, hab⟩]
  · rintro (⟨b, hb, hab⟩ | ⟨b, hb, hab⟩)
    exacts [⟨b, Or.inl hb, hab⟩, ⟨b, Or.inr hb, hab⟩]

/-- **Lemma 5.3(1)** (Paper II at main 556a49f3, ALG-044), *Where the full regime comes from*: if
`Req(L) ⊆ R`, then `L` is in the full regime for every `B` and `R`, in every linear contraction
system, stellar resolution included. -/
theorem full_of_presented_subset {L R : Set Ty} (h : K.presented L ⊆ R) (B : Set Sym) :
    K.Full L B R :=
  fun _ b _ hb he => h ⟨b, hb, he.1⟩

/-- **Lemma 5.3(2)** (ALG-044): `L` is in the full regime for `B` and `R` exactly when every type
in `L` with a partner in `L` on `B` lies in `R`, `Req_B(L) ∩ L ⊆ R`, where
`Req_B(L) = Req(L) ∩ 𝕋_B`. -/
theorem full_iff_presented_inter_subset {L R : Set Ty} {B : Set Sym} :
    K.Full L B R ↔ K.presented L ∩ K.typesOn B ∩ L ⊆ R := by
  constructor
  · rintro h a ⟨⟨⟨b, hb, hab⟩, haB⟩, ha⟩
    exact h ha hb ⟨hab, haB⟩
  · intro h a b ha hb he
    exact h ⟨⟨⟨b, hb, he.1⟩, he.2⟩, ha⟩

/-- **Lemma 5.3(2)** (ALG-044), as the paper first reads it: `L` is in the full regime for `B` and
`R` exactly when adding `Req(L)` to `R` changes no requirement on `B` of a type in `L`. -/
theorem full_iff_union_presented_inter_eq {L R : Set Ty} {B : Set Sym} :
    K.Full L B R ↔ (R ∪ K.presented L) ∩ K.typesOn B ∩ L = R ∩ K.typesOn B ∩ L := by
  rw [full_iff_presented_inter_subset]
  constructor
  · intro h
    refine Set.Subset.antisymm ?_
      (Set.inter_subset_inter_left _ (Set.inter_subset_inter_left _ Set.subset_union_left))
    rintro a ⟨⟨haR | haP, haB⟩, ha⟩
    exacts [⟨⟨haR, haB⟩, ha⟩, ⟨⟨h ⟨⟨haP, haB⟩, ha⟩, haB⟩, ha⟩]
  · rintro h a ⟨⟨haP, haB⟩, ha⟩
    have haR : a ∈ (R ∪ K.presented L) ∩ K.typesOn B ∩ L := ⟨⟨Or.inr haP, haB⟩, ha⟩
    rw [h] at haR
    exact haR.1.1

/-! ## The privacy conditions give the conditions of Corollary 5.10 -/

/-- In the proof of **Theorem 5.24** (ALG-063): when no type of `L_Y` is on `A`, as (P1) gives,
and `Req(L_X) ⊆ R_X`, the representation invariant of `X`, the set `L_X ∪ L_Y` is in the full
regime for `A` and `R_X`, since the ends of an edge on `A` are types of `X`. -/
theorem full_union_of_disjoint {LX LY RX : Set Ty} {A : Set Sym}
    (hY : Disjoint LY (K.typesOn A)) (hX : K.presented LX ⊆ RX) : K.Full (LX ∪ LY) A RX := by
  intro a b _ hb he
  have hbX : b ∈ LX := hb.resolve_right fun hbY => Set.disjoint_left.1 hY hbY he.symm.2
  exact hX ⟨b, hbX, he.1⟩

/-- Condition (b) of Corollary 5.10 in the proof of **Theorem 5.24** (ALG-063): under (P1) and the
representation invariant of `X`, `L_X ∪ L_Y` is in the covering regime for `A ∩ B` and `R_X`. -/
theorem covering_union_of_disjoint {LX LY RX : Set Ty} {A B : Set Sym}
    (hY : Disjoint LY (K.typesOn A)) (hX : K.presented LX ⊆ RX) :
    K.Covering (LX ∪ LY) (A ∩ B) RX :=
  ((full_union_of_disjoint hY hX).mono subset_rfl Set.inter_subset_left).covering

/-- Condition (a) of Corollary 5.10 in the proof of **Theorem 5.24** (ALG-063), for `R₁ = R_X` and
`R₂ = R_X ∪ R_Y`: under (P1), and (P2) `Req_A(Y) ∩ L_X ⊆ R_X` with `Req_A(Y) = R_Y ∩ 𝕋_A`,
`R_X ⊆ R₂`, and a type of `L_X ∪ L_Y` on `A ∖ B` in `R_Y` is a type of `X` in `R_X`. -/
theorem twoRequirements_union_of_privacy {LX LY RX RY : Set Ty} {A B : Set Sym}
    (hY : Disjoint LY (K.typesOn A)) (hP2 : RY ∩ K.typesOn A ∩ LX ⊆ RX) :
    RX ∩ K.typesOn A ∩ (LX ∪ LY) ⊆ RX ∪ RY ∧
      (RX ∪ RY) ∩ K.typesOn (A \ B) ∩ (LX ∪ LY) ⊆ RX := by
  refine ⟨fun a ha => Or.inl ha.1.1, ?_⟩
  rintro a ⟨⟨haX | haY, f, hf, hfa⟩, ha⟩
  · exact haX
  · have haA : a ∈ K.typesOn A := ⟨f, hf.1, hfa⟩
    exact hP2 ⟨⟨haY, haA⟩, ha.resolve_right fun h => Set.disjoint_left.1 hY h haA⟩

/-! ## Programmes and their sums (Definition 4.6) -/

namespace GroupoidOver

variable {I : Type u} [Groupoid.{v} I] {J : Type u'} [Groupoid.{v'} J]

/-- The *labels* `labels(X)` of a groupoid over `R_k` (Definition 4.6, ALG-030): the types of its
configurations `C_x`. -/
def labels (X : K.GroupoidOver I) : Set Ty :=
  {a | ∃ x, ∃ p ∈ K.positions (X.config x), K.typ (X.config x) p = a}

/-- The configurations of a groupoid over `R_k` have their types among its labels. -/
theorem typesIn_labels (X : K.GroupoidOver I) (x : I) : K.TypesIn X.labels (X.config x) :=
  fun p hp => ⟨x, p, hp, rfl⟩

/-- The sum `X + X'` of two groupoids over `R_k`: the disjoint union of
`Algebra/GroupoidSums.lean`, over `R_k` by `p` on `I` and `p'` on `J`. -/
abbrev sum (X : K.GroupoidOver I) (X' : K.GroupoidOver J) : K.GroupoidOver (I ⊕ J) :=
  _root_.Contraction.GroupoidOver.sum X X'

/-- The labels of a sum are those of its two parts. -/
theorem labels_sum (X : K.GroupoidOver I) (X' : K.GroupoidOver J) :
    (X.sum X').labels = X.labels ∪ X'.labels := by
  ext a
  constructor
  · rintro ⟨x | x, p, hp, rfl⟩
    exacts [Or.inl ⟨x, p, hp, rfl⟩, Or.inr ⟨x, p, hp, rfl⟩]
  · rintro (⟨x, p, hp, rfl⟩ | ⟨x, p, hp, rfl⟩)
    exacts [⟨Sum.inl x, p, hp, rfl⟩, ⟨Sum.inr x, p, hp, rfl⟩]

/-- A sum restricts to its first part along the inclusion of `I`. -/
theorem keeps_toValued_sum_inl (X : K.GroupoidOver I) (X' : K.GroupoidOver J) :
    ValuedGroupoid.Keeps X.toValued (X.sum X').toValued (Sum.inl_ I J) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- A sum restricts to its second part along the inclusion of `J`. -/
theorem keeps_toValued_sum_inr (X : K.GroupoidOver I) (X' : K.GroupoidOver J) :
    ValuedGroupoid.Keeps X'.toValued (X.sum X').toValued (Sum.inr_ I J) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- A sum of two groupoids over `R_k` finite in each degree is finite in each degree. -/
theorem FiniteInEachDegree.sum {X : K.GroupoidOver I} {X' : K.GroupoidOver J}
    (hX : X.FiniteInEachDegree) (hX' : X'.FiniteInEachDegree) :
    (X.sum X').FiniteInEachDegree :=
  ValuedGroupoid.finiteInEachDegree_of_keeps (keeps_toValued_sum_inl X X')
    (keeps_toValued_sum_inr X X') hX hX'

variable [Infinite Pos]

/-- **The series of a sum** (after Definition 4.6, ALG-030): `μ(X + X') = μ(X) + μ(X')`, for `X`
and `X'` finite in each degree. -/
theorem series_sum {X : K.GroupoidOver I} {X' : K.GroupoidOver J} (hX : X.FiniteInEachDegree)
    (hX' : X'.FiniteInEachDegree) : (X.sum X').series = X.series + X'.series :=
  ValuedGroupoid.series_eq_add_of_keeps (keeps_toValued_sum_inl X X')
    (keeps_toValued_sum_inr X X') hX hX'

/-- The series of a groupoid over `R_k` whose configurations have their types in `L` lies in
`Λ_L[[z]]`. -/
theorem series_mem_seriesIn_typedAlgebra (X : K.GroupoidOver I) {L : Set Ty}
    (hL : ∀ x, K.TypesIn L (X.config x)) : X.series ∈ seriesIn (K.typedAlgebra L) :=
  mem_seriesIn.2 fun d => by
    rw [X.coeff_series]
    exact finsum_mem_induction (· ∈ K.typedAlgebra L) (Submodule.zero_mem _)
      (fun _ _ => Submodule.add_mem _) fun κ _ => K.single_mem_supportedAlgebra
        ((K.rep_classOf_iff (fun π C => K.typesIn_smul_iff π C) _).2 (hL κ.out)) _

end GroupoidOver

variable (K)

/-- **A programme** of a linear contraction system (Paper II at main 556a49f3, Definition 4.6,
ALG-030, over `R_k` as Section 4.3 reads it): a groupoid over `R_k` with degrees at least `1` and
a requirement `Req(X)`, a set of types that contains every type with a partner among the labels of
`X`, the *representation invariant* `Req(labels(X)) ⊆ Req(X)`. The paper's programmes also have
finite hom-sets; the results that need them ask `[∀ x x', Finite (x ⟶ x')]`, which sums keep
(`finite_hom_sum`). -/
structure Programme (I : Type u) [Groupoid.{v} I] where
  /-- The groupoid over `R_k`: the functor `p`, the weights and the degrees. -/
  toGroupoidOver : K.GroupoidOver I
  /-- The requirement `Req(X)`. -/
  requirement : Set Ty
  /-- The degrees are at least `1`. -/
  one_le_degree (x : I) : 1 ≤ toGroupoidOver.degree x
  /-- The representation invariant `Req(labels(X)) ⊆ Req(X)`. -/
  presented_labels_subset : K.presented toGroupoidOver.labels ⊆ requirement

namespace Programme

variable {K} {I : Type u} [Groupoid.{v} I] {J : Type u'} [Groupoid.{v'} J]

/-- **The sum** `X + Y` of two programmes (Definition 4.6, ALG-030): the disjoint union, with the
requirement `Req(X + Y) := Req(X) ∪ Req(Y)`. It keeps the representation invariant, since
`Req(labels(X + Y)) = Req(labels(X)) ∪ Req(labels(Y))`. -/
def sum (X : K.Programme I) (Y : K.Programme J) : K.Programme (I ⊕ J) where
  toGroupoidOver := X.toGroupoidOver.sum Y.toGroupoidOver
  requirement := X.requirement ∪ Y.requirement
  one_le_degree
    | .inl x => X.one_le_degree x
    | .inr y => Y.one_le_degree y
  presented_labels_subset := by
    rw [GroupoidOver.labels_sum, presented_union]
    exact Set.union_subset_union X.presented_labels_subset Y.presented_labels_subset

/-- The requirement of a sum (Definition 4.6): `Req(X + Y) = Req(X) ∪ Req(Y)`. -/
theorem requirement_sum (X : K.Programme I) (Y : K.Programme J) :
    (X.sum Y).requirement = X.requirement ∪ Y.requirement :=
  rfl

/-- The labels of a sum: `labels(X + Y) = labels(X) ∪ labels(Y)`. -/
theorem labels_sum (X : K.Programme I) (Y : K.Programme J) :
    (X.sum Y).toGroupoidOver.labels = X.toGroupoidOver.labels ∪ Y.toGroupoidOver.labels :=
  GroupoidOver.labels_sum X.toGroupoidOver Y.toGroupoidOver

/-- **The privacy conditions** on `Y` relative to `X` and `A` (Definition 5.23, ALG-062). -/
structure Private (Y : K.Programme J) (X : K.Programme I) (A : Set Sym) : Prop where
  /-- (P1): `Y` has no occurrence on `A`. -/
  noOccurrence (y : J) : K.NoPositionOn A (Y.toGroupoidOver.config y)
  /-- (P2): the requirement of `Y` adds no requirement on `A` to the labels of `X`,
  `Req_A(Y) ∩ labels(X) ⊆ Req(X)`, with `Req_A(Y) = Req(Y) ∩ 𝕋_A`. -/
  requirement_inter_subset : Y.requirement ∩ K.typesOn A ∩ X.toGroupoidOver.labels ⊆ X.requirement

/-- Under (P1) no label of `Y` is on `A`. -/
theorem Private.disjoint_labels {Y : K.Programme J} {X : K.Programme I} {A : Set Sym}
    (h : Y.Private X A) : Disjoint Y.toGroupoidOver.labels (K.typesOn A) :=
  Set.disjoint_left.2 fun _ ⟨y, p, hp, hpa⟩ => hpa ▸ h.noOccurrence y p hp

variable [CharZero k] [Infinite Pos]

/-- **Theorem 5.24 for programmes, on their series** (Paper II at main 556a49f3, ALG-063),
*Weighted staging*: under (C1)–(C4), for programmes `X` and `Y` finite in each degree, and `Y`
with (P1) and (P2) relative to `X` and `A`, with `R = Req(X) ∪ Req(Y) = Req(X + Y)`,
`log E_{B,R}[e^{log E_{A,Req(X)}[e^{μ(X)}] + μ(Y)}] = log E_{A ∪ B,R}[e^{μ(X + Y)}]`. With `X_A`
a programme finite in each degree, Theorem 4.9 for `X_A`, `(X_A + Y)_B` and `(X + Y)_{A ∪ B}`,
`μ(Z_C) = log E_{C,Req(Z)}[e^{μ(Z)}]`, and Definition 4.7, `Req(Z_C) = Req(Z)`, this is
`μ((X_A + Y)_B) = μ((X + Y)_{A ∪ B})`, which `Programme.series_execution_sum_execution` of
`ContractionSystems/Executions.lean` proves for the executions as programmes. The proof is the
paper's: `μ(X + Y) = μ(X) + μ(Y)` (`GroupoidOver.series_sum`); (a) and (b) on the labels of
`X + Y` (`twoRequirements_union_of_privacy`, `covering_union_of_disjoint`); and
`algebraExecution_algebraExecution_add_of_twoRequirements`. -/
theorem algebraExecution_algebraExecution_sum (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local)
    (h4 : K.Staged) {X : K.Programme I} {Y : K.Programme J}
    (hX : X.toGroupoidOver.FiniteInEachDegree) (hY : Y.toGroupoidOver.FiniteInEachDegree)
    {A B : Set Sym} (hP : Y.Private X A) :
    K.algebraExecution (X.sum Y).requirement B
        (K.algebraExecution X.requirement A X.toGroupoidOver.series + Y.toGroupoidOver.series) =
      K.algebraExecution (X.sum Y).requirement (A ∪ B) (X.sum Y).toGroupoidOver.series := by
  have hYA := hP.disjoint_labels
  have hT : Y.toGroupoidOver.series ∈ seriesIn (K.noPositionAlgebra A) := by
    rw [noPositionAlgebra_eq_typedAlgebra]
    exact Y.toGroupoidOver.series_mem_seriesIn_typedAlgebra hP.noOccurrence
  rw [show (X.sum Y).toGroupoidOver.series = X.toGroupoidOver.series + Y.toGroupoidOver.series from
    GroupoidOver.series_sum hX hY]
  exact K.algebraExecution_algebraExecution_add_of_twoRequirements h1 h2 h3 h4
    (L := X.toGroupoidOver.labels ∪ Y.toGroupoidOver.labels)
    (twoRequirements_union_of_privacy hYA hP.requirement_inter_subset)
    (covering_union_of_disjoint hYA X.presented_labels_subset)
    (X.toGroupoidOver.constantCoeff_series X.one_le_degree)
    (X.toGroupoidOver.series_mem_seriesIn_typedAlgebra fun x p hp => Or.inl ⟨x, p, hp, rfl⟩)
    (Y.toGroupoidOver.constantCoeff_series Y.one_le_degree)
    (Y.toGroupoidOver.series_mem_seriesIn_typedAlgebra fun y p hp => Or.inr ⟨y, p, hp, rfl⟩) hT

end Programme

end LinearContractionSystem

end Contraction
