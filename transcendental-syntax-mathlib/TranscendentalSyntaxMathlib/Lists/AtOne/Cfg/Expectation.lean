import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Expectation
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Rules
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Product

/-!
# The expectation at 1

Paper III (Logic) at main 0e8f3800, Section 8, the expectation before Definition 8.1 (LOG-125),
`E_S[Z] := ∑_K Z(K) ∑_M K⟨M⟩` over the configurations `K` and the complete solvable matchings
`M` on `S` of a fixed list of each, and the facts (E1) and (E2) of the proof of Theorem 8.3
(LOG-127), `app-proofs-configurations.tex`.

* **Counts** (`expectCount`): the residuals `K⟨M⟩` of the complete solvable matchings on `A` of
  a configuration, with their numbers, read in any representing family (`expectCount_ofFamily`).
  They are the coefficients of Paper II's expectation `E_A` on the configuration algebra over
  `ℚ` (`castCount_expectCount`, Paper II's Proposition 5.2), so Paper II's Theorem 5.3 passes to
  them: with no literal on `A` a factor comes out (`expectCount_mul_of_free`), the counts compose
  (`expectCount_union`, for all `A` and `B`), and on `∅` nothing moves (`expectCount_empty`).
* **Contractions** keep heads (`heads_residual_subset`), sortedness (`sorted_residual`) and
  images along injective maps of symbols (`residual_mapSymbols`), so the counts do
  (`expectCount_mapSymbols`).
* **The expectation of a series** (`CfgSeries.expect`) keeps all sums and multiples
  (`CfgSeries.expect_tsum`, `CfgSeries.expect_smul`). (E1): `E_A[F · G] = F · E_A[G]` when `F` has
  no literal on `A` (`CfgSeries.expect_mul_of_supportedOn`); (E2): `E_B[E_A[F]] = E_{A ∪ B}[F]`
  (`CfgSeries.expect_expect`), for all `A` and `B`, where the paper states it for disjoint sets;
  `E_∅[F] = F` (`CfgSeries.expect_empty`); images along injective maps of symbols commute with it
  (`CfgSeries.pushforward_expect`).

Package declarations used: Paper II's `IsPair`, `IsMatching`, `Solvable`, `IsClosed`,
`residual`, `residual_eq`, `free_residual_iff_isClosed`, `solvableMatchings`,
`expectationMap`, `expectationMap_ofFamily`, `expectationMap_mul_of_mem_free`,
`expectationMap_comp`, `expectationMap_of_mem_free`, `single_mem_freeSubmodule`,
`Configuration.family`, `Configuration.ofFamily`; `principal_mapSymbols`, `solves_pull`,
`solves_mapSymbols`, `within_of_principal` (from `AtOne.Prog.Symbols`); `Item.Sorted`,
`Configuration.Sorted` (from `AtOne.Prog.Rules`).
-/

namespace Contraction

open TranscendentalSyntax FiniteUnification AtOne

universe u v

/-! ## Contractions -/

section Residuals

variable {S : Type u} {S' : Type v}

theorem Configuration.heads_ofMultiset (m : Multiset (Item S)) :
    (Configuration.ofMultiset m).heads = {p | ∃ x ∈ m, Item.head x = some p} := by
  refine Quotient.inductionOn m fun L => ?_
  show (Configuration.ofMultiset (L : Multiset (Item S))).heads = _
  rw [Configuration.ofMultiset_coe, Configuration.heads_mk]
  ext p
  simp [listHeads]

theorem Configuration.heads_ofFamily {ι : Type*} [Fintype ι] (e : ι → Item S) :
    (Configuration.ofFamily e).heads = {p | ∃ i, Item.head (e i) = some p} := by
  rw [Configuration.ofFamily, Configuration.heads_ofMultiset]
  ext p
  simp only [Set.mem_ofPred_eq, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    exact ⟨_, ⟨i, rfl⟩, h⟩

/-- A contraction keeps the heads of the items outside its pairs. -/
theorem heads_residual_subset {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → Item S)
    (M : Finset (ι × ι)) : (residual e M).heads ⊆ (Configuration.ofFamily e).heads := by
  rw [residual, Configuration.heads_ofFamily, Configuration.heads_ofFamily]
  rintro p ⟨r, hr⟩
  refine ⟨r.1, ?_⟩
  rwa [residualFamily, Item.head_subst] at hr

theorem Configuration.ofMultiset_map_mapSymbols (φ ψ : S → S') (m : Multiset (Item S)) :
    Configuration.ofMultiset (m.map (Item.mapSymbols φ ψ)) =
      (Configuration.ofMultiset m).mapSymbols φ ψ := by
  refine Quotient.inductionOn m fun L => ?_
  show Configuration.ofMultiset (((L : Multiset (Item S))).map (Item.mapSymbols φ ψ)) =
    (Configuration.ofMultiset (L : Multiset (Item S))).mapSymbols φ ψ
  rw [Multiset.map_coe, Configuration.ofMultiset_coe, Configuration.ofMultiset_coe,
    Configuration.mapSymbols_mk]
  rfl

theorem Configuration.ofFamily_mapSymbols {ι : Type*} [Fintype ι] (φ ψ : S → S')
    (e : ι → Item S) :
    Configuration.ofFamily (fun i => Item.mapSymbols φ ψ (e i)) =
      (Configuration.ofFamily e).mapSymbols φ ψ := by
  rw [Configuration.ofFamily, Configuration.ofFamily, ← Configuration.ofMultiset_map_mapSymbols,
    Multiset.map_map]
  rfl

variable {ι : Type*} {φ ψ : S → S'}

theorem Item.arg_mapSymbols (x : Item S) :
    Item.arg (Item.mapSymbols φ ψ x) = Term.mapSymbols ψ (Item.arg x) := by
  cases x <;> rfl

theorem Item.head_mapSymbols_eq_some (hφ : Function.Injective φ) {x : Item S} {s : Sign}
    {f : S} : Item.head (Item.mapSymbols φ ψ x) = some (s, φ f) ↔ Item.head x = some (s, f) := by
  cases x with
  | term t => simp [Item.mapSymbols, Item.head]
  | literal a => simp [Item.mapSymbols, Item.head, Literal.mapSymbols, hφ.eq_iff]

theorem isLiteralOn_mapSymbols_iff (hφ : Function.Injective φ) {A : Set S} {x : Item S} :
    IsLiteralOn (φ '' A) (Item.mapSymbols φ ψ x) ↔ IsLiteralOn A x := by
  cases x with
  | term t => exact Iff.rfl
  | literal a => exact hφ.mem_set_image

theorem isPair_mapSymbols_iff (hφ : Function.Injective φ) {A : Set S} {e : ι → Item S}
    {P : ι × ι} : IsPair (φ '' A) (fun i => Item.mapSymbols φ ψ (e i)) P ↔ IsPair A e P := by
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, h₁, h₂⟩
    exact ⟨f, hf, (Item.head_mapSymbols_eq_some hφ).1 h₁, (Item.head_mapSymbols_eq_some hφ).1 h₂⟩
  · rintro ⟨f, hf, h₁, h₂⟩
    exact ⟨φ f, ⟨f, hf, rfl⟩, (Item.head_mapSymbols_eq_some hφ).2 h₁,
      (Item.head_mapSymbols_eq_some hφ).2 h₂⟩

theorem isMatching_mapSymbols_iff (hφ : Function.Injective φ) {A : Set S} {e : ι → Item S}
    {M : Finset (ι × ι)} :
    IsMatching (φ '' A) (fun i => Item.mapSymbols φ ψ (e i)) M ↔ IsMatching A e M :=
  ⟨fun h => ⟨fun P hP => (isPair_mapSymbols_iff hφ).1 (h.isPair P hP), h.fst_inj, h.snd_inj⟩,
    fun h => ⟨fun P hP => (isPair_mapSymbols_iff hφ).2 (h.isPair P hP), h.fst_inj, h.snd_inj⟩⟩

theorem equations_mapSymbols (e : ι → Item S) (M : Finset (ι × ι)) :
    equations (fun i => Item.mapSymbols φ ψ (e i)) M =
      (equations e M).map (Equation.mapSymbols ψ) := by
  simp only [equations, List.map_map]
  refine List.map_congr_left fun P _ => ?_
  simp [equation, Equation.mapSymbols, Item.arg_mapSymbols]

theorem solvable_mapSymbols_iff (hψ : Function.Injective ψ) {e : ι → Item S}
    {M : Finset (ι × ι)} :
    Solvable (fun i => Item.mapSymbols φ ψ (e i)) M ↔ Solvable e M := by
  rw [Solvable, Solvable, equations_mapSymbols]
  exact ⟨fun ⟨_, h⟩ => ⟨_, solves_pull hψ h⟩, fun ⟨_, h⟩ => ⟨_, solves_mapSymbols h ψ⟩⟩

variable [DecidableEq ι]

theorem isClosed_mapSymbols_iff (hφ : Function.Injective φ) {A : Set S} {e : ι → Item S}
    {M : Finset (ι × ι)} :
    IsClosed (φ '' A) (fun i => Item.mapSymbols φ ψ (e i)) M ↔ IsClosed A e M := by
  simp only [IsClosed, isLiteralOn_mapSymbols_iff hφ]

/-- **Contraction along an injective map of symbols**: the contraction of the image is the image
of the contraction. -/
theorem residual_mapSymbols [Fintype ι] (hψ : Function.Injective ψ) {e : ι → Item S}
    {M : Finset (ι × ι)} (hM : Solvable e M) :
    residual (fun i => Item.mapSymbols φ ψ (e i)) M = (residual e M).mapSymbols φ ψ := by
  have hθ : Principal (equations (fun i => Item.mapSymbols φ ψ (e i)) M)
      fun x => Term.mapSymbols ψ (unifierOf e M x) := by
    rw [equations_mapSymbols]
    exact principal_mapSymbols hψ (principal_unifierOf hM)
  rw [residual_eq hθ, residual, ← Configuration.ofFamily_mapSymbols]
  congr 1
  funext r
  exact (Item.mapSymbols_subst φ ψ _ _).symm

theorem Configuration.free_empty (C : Configuration S) : C.Free ∅ :=
  Configuration.free_iff_heads.2 fun _ _ h => h

end Residuals

section Sorted

variable {α Γ : Type u}

theorem Configuration.sorted_ofMultiset (m : Multiset (Item (α ⊕ Γ))) :
    (Configuration.ofMultiset m).Sorted ↔ ∀ x ∈ m, Item.Sorted x := by
  refine Quotient.inductionOn m fun L => ?_
  show (Configuration.ofMultiset (L : Multiset (Item (α ⊕ Γ)))).Sorted ↔
    ∀ x ∈ (L : Multiset (Item (α ⊕ Γ))), Item.Sorted x
  rw [Configuration.ofMultiset_coe, Configuration.sorted_mk]
  simp [Clause.Sorted]

theorem Configuration.sorted_ofFamily {ι : Type*} [Fintype ι] (e : ι → Item (α ⊕ Γ)) :
    (Configuration.ofFamily e).Sorted ↔ ∀ i, Item.Sorted (e i) := by
  rw [Configuration.ofFamily, Configuration.sorted_ofMultiset]
  simp

end Sorted

end Contraction

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification
open scoped ENNReal

universe u v

/-! ## Sorted contractions -/

section Sorted

variable {α Γ : Type u}

theorem Item.Sorted.arg {x : Item (α ⊕ Γ)} (hx : Item.Sorted x) :
    Term.Within (· ∈ Set.range Sum.inr) (Item.arg x) := by
  cases x with
  | term t => exact hx
  | literal a => exact hx.2

/-- **A contraction of a sorted family is sorted**: its principal unifier takes its symbols from
the arguments of the family. -/
theorem sorted_residual {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → Item (α ⊕ Γ)}
    (he : ∀ i, Item.Sorted (e i)) {M : Finset (ι × ι)} (hM : Solvable e M) :
    (residual e M).Sorted := by
  have hw := within_of_principal (principal_unifierOf hM) fun q hq => by
    obtain ⟨P, -, rfl⟩ := mem_equations.1 hq
    exact ⟨(he P.1).arg, (he P.2).arg⟩
  rw [residual, Configuration.sorted_ofFamily]
  exact fun r => (he r.1).subst hw

end Sorted

/-! ## Counts of complete solvable matchings -/

section Counts

variable {S : Type u} {S' : Type v}

open Classical in
/-- The residuals of the complete solvable matchings on `A` of a configuration, each with the
number of matchings that give it, in its chosen representing family (Paper III at main
0e8f3800, Section 8, before Definition 8.1). -/
noncomputable def expectCount (A : Set S) (C : Configuration S) : Configuration S →₀ ℕ :=
  ∑ M ∈ solvableMatchings A C.family with IsClosed A C.family M,
    Finsupp.single (residual C.family M) 1

/-- Counts read as elements of Paper II's configuration algebra over `ℚ`. -/
noncomputable def castCount : (Configuration S →₀ ℕ) →+ ConfigurationAlgebra ℚ S :=
  (MonoidAlgebra.coeffAddEquiv.symm : (Configuration S →₀ ℚ) ≃+ ConfigurationAlgebra ℚ S
    ).toAddMonoidHom.comp (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℚ))

theorem castCount_single (D : Configuration S) (n : ℕ) :
    castCount (Finsupp.single D n) = MonoidAlgebra.single D (n : ℚ) := by
  simp [castCount, Finsupp.mapRange_single]

theorem castCount_injective : Function.Injective (castCount (S := S)) := by
  intro c c' h
  have h' := MonoidAlgebra.coeffAddEquiv.symm.injective h
  exact Finsupp.mapRange_injective _ (map_zero (Nat.castAddMonoidHom ℚ)) Nat.cast_injective h'

theorem castCount_eq_sum (c : Configuration S →₀ ℕ) :
    castCount c = c.sum fun D n => n • MonoidAlgebra.single D (1 : ℚ) := by
  conv_lhs => rw [← Finsupp.sum_single c]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun D _ => ?_
  rw [castCount_single, ← nsmul_one, MonoidAlgebra.smul_single]

theorem castCount_mapDomain_mul (c : Configuration S →₀ ℕ) (C : Configuration S) :
    castCount (c.mapDomain (C * ·)) = castCount c * MonoidAlgebra.single C 1 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [Finsupp.mapDomain_add, map_add, map_add, hc, hc', add_mul]
  | single D n =>
    rw [Finsupp.mapDomain_single, castCount_single, castCount_single,
      MonoidAlgebra.single_mul_single, mul_one, mul_comm D C]

/-- **The counts are Paper II's expectation** (Paper II's Proposition 5.2, `E_A[C] = ∑ C/M`
over the closed solvable matchings on `A`): read over `ℚ`, they are `E_A[C]`. -/
theorem castCount_expectCount (A : Set S) (C : Configuration S) :
    castCount (expectCount A C) = expectationMap ℚ A (MonoidAlgebra.single C 1) := by
  conv_rhs => rw [← Configuration.ofFamily_family C]
  rw [expectationMap_ofFamily, expectCount, map_sum]
  simp only [castCount_single, Nat.cast_one]

open Classical in
/-- The counts in any representing family. -/
theorem expectCount_ofFamily (A : Set S) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → Item S) :
    expectCount A (Configuration.ofFamily e) =
      ∑ M ∈ solvableMatchings A e with IsClosed A e M, Finsupp.single (residual e M) 1 := by
  apply castCount_injective
  rw [castCount_expectCount, expectationMap_ofFamily, map_sum]
  simp only [castCount_single, Nat.cast_one]

/-- On `∅` nothing is matched: the count is the configuration itself, once. -/
theorem expectCount_empty (C : Configuration S) : expectCount ∅ C = Finsupp.single C 1 := by
  apply castCount_injective
  rw [castCount_expectCount, castCount_single, Nat.cast_one]
  exact expectationMap_of_mem_free (single_mem_freeSubmodule (Configuration.free_empty C))

/-- **(E1) on configurations**, from Paper II's Theorem 5.3(2): a factor with no literal on `A`
comes out of the count. -/
theorem expectCount_mul_of_free {A : Set S} {C : Configuration S} (hC : C.Free A)
    (C' : Configuration S) :
    expectCount A (C * C') = (expectCount A C').mapDomain (C * ·) := by
  apply castCount_injective
  have h : MonoidAlgebra.single (C' * C) (1 : ℚ) =
      MonoidAlgebra.single C' 1 * MonoidAlgebra.single C 1 := by
    rw [MonoidAlgebra.single_mul_single, one_mul]
  rw [castCount_expectCount, castCount_mapDomain_mul, castCount_expectCount, mul_comm C C', h,
    expectationMap_mul_of_mem_free _ (single_mem_freeSubmodule hC)]

/-- **(E2) on configurations**, from Paper II's Theorem 5.3(3), for all `A` and `B`: the count on
`A ∪ B` is the count on `B` of the count on `A`. -/
theorem expectCount_union (A B : Set S) (C : Configuration S) :
    expectCount (A ∪ B) C = (expectCount A C).sum fun D n => n • expectCount B D := by
  apply castCount_injective
  rw [castCount_expectCount, ← expectationMap_comp A B, mul_apply_eq_comp,
    ← castCount_expectCount, castCount_eq_sum, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun D _ => ?_
  rw [map_nsmul, map_nsmul, castCount_expectCount]

theorem exists_of_mem_support_expectCount {A : Set S} {C D : Configuration S}
    (hD : D ∈ (expectCount A C).support) :
    ∃ M, Solvable C.family M ∧ IsClosed A C.family M ∧ residual C.family M = D := by
  classical
  have h := Finsupp.support_finsetSum hD
  simp only [Finset.mem_biUnion, Finset.mem_filter] at h
  obtain ⟨M, ⟨hM, hcl⟩, hD⟩ := h
  have hD' := Finsupp.support_single_subset hD
  rw [Finset.mem_singleton] at hD'
  exact ⟨M, (mem_solvableMatchings.1 hM).2, hcl, hD'.symm⟩

/-- **Support**: the residuals have no literal on `A`, and their heads are heads of the
configuration. -/
theorem free_of_mem_support_expectCount {A : Set S} {C D : Configuration S}
    (hD : D ∈ (expectCount A C).support) : D.Free A := by
  obtain ⟨M, -, hcl, rfl⟩ := exists_of_mem_support_expectCount hD
  exact free_residual_iff_isClosed.2 hcl

theorem heads_subset_of_mem_support_expectCount {A : Set S} {C D : Configuration S}
    (hD : D ∈ (expectCount A C).support) : D.heads ⊆ C.heads := by
  obtain ⟨M, -, -, rfl⟩ := exists_of_mem_support_expectCount hD
  have h := heads_residual_subset C.family M
  rwa [Configuration.ofFamily_family] at h

theorem sorted_of_mem_support_expectCount {α Γ : Type u} {A : Set (α ⊕ Γ)}
    {C D : Configuration (α ⊕ Γ)} (hC : C.Sorted) (hD : D ∈ (expectCount A C).support) :
    D.Sorted := by
  obtain ⟨M, hM, -, rfl⟩ := exists_of_mem_support_expectCount hD
  refine sorted_residual (fun i => ?_) hM
  rw [← Configuration.ofFamily_family C, Configuration.sorted_ofFamily] at hC
  exact hC i

/-- **Counts along injective maps of symbols**: the count of the image on the image of `A` is the
image of the count. -/
theorem expectCount_mapSymbols {φ ψ : S → S'} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) (A : Set S) (C : Configuration S) :
    expectCount (φ '' A) (C.mapSymbols φ ψ) =
      (expectCount A C).mapDomain (Configuration.mapSymbols φ ψ) := by
  classical
  have hC : C.mapSymbols φ ψ =
      Configuration.ofFamily fun i => Item.mapSymbols φ ψ (C.family i) := by
    rw [Configuration.ofFamily_mapSymbols, Configuration.ofFamily_family]
  rw [hC, expectCount_ofFamily, expectCount,
    ← Finsupp.mapDomain.addMonoidHom_apply, map_sum]
  have hset : ∀ M, (M ∈ solvableMatchings (φ '' A) (fun i => Item.mapSymbols φ ψ (C.family i)) ∧
      IsClosed (φ '' A) (fun i => Item.mapSymbols φ ψ (C.family i)) M) ↔
      (M ∈ solvableMatchings A C.family ∧ IsClosed A C.family M) := fun M => by
    rw [mem_solvableMatchings, mem_solvableMatchings, isMatching_mapSymbols_iff hφ,
      solvable_mapSymbols_iff hψ, isClosed_mapSymbols_iff hφ]
  rw [show (solvableMatchings (φ '' A) (fun i => Item.mapSymbols φ ψ (C.family i))).filter
      (fun M => IsClosed (φ '' A) (fun i => Item.mapSymbols φ ψ (C.family i)) M) =
      (solvableMatchings A C.family).filter (fun M => IsClosed A C.family M) by
    ext M
    simp only [Finset.mem_filter]
    exact hset M]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
    residual_mapSymbols hψ (mem_solvableMatchings.1 (Finset.mem_filter.1 hM).1).2]

end Counts

/-! ## The expectation of a series -/

namespace CfgSeries

variable {S : Type u} {S' : Type v}

/-- Counts read as series. -/
noncomputable def ofCount : (Configuration S →₀ ℕ) →+ CfgSeries S where
  toFun c E := (c E : ℝ≥0∞)
  map_zero' := by
    ext E
    simp
  map_add' c c' := by
    ext E
    show ((c + c') E : ℝ≥0∞) = (c E : ℝ≥0∞) + (c' E : ℝ≥0∞)
    rw [FunLike.coe_add, Pi.add_apply, Nat.cast_add]

@[simp] theorem ofCount_apply (c : Configuration S →₀ ℕ) (E : Configuration S) :
    ofCount c E = (c E : ℝ≥0∞) :=
  rfl

theorem ofCount_single (D : Configuration S) (n : ℕ) :
    ofCount (Finsupp.single D n) = single D (n : ℝ≥0∞) := by
  ext E
  by_cases h : E = D
  · subst h
    simp
  · rw [ofCount_apply, Finsupp.single_eq_of_ne h, single_apply_of_ne h, Nat.cast_zero]

theorem ofCount_mapDomain_mul (c : Configuration S →₀ ℕ) (K : Configuration S) :
    ofCount (c.mapDomain (K * ·)) = single K 1 * ofCount c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [Finsupp.mapDomain_add, map_add, map_add, hc, hc', mul_add]
  | single D n =>
    rw [Finsupp.mapDomain_single, ofCount_single, ofCount_single, single_mul_single, one_mul]

theorem pushforward_ofCount (F : Configuration S → Configuration S') (c : Configuration S →₀ ℕ) :
    pushforward F (ofCount c) = ofCount (c.mapDomain F) := by
  induction c using Finsupp.induction_linear with
  | zero =>
    ext D
    simp [pushforward_apply]
  | add c c' hc hc' => rw [map_add, pushforward_add, hc, hc', Finsupp.mapDomain_add, map_add]
  | single D n => rw [ofCount_single, pushforward_single, Finsupp.mapDomain_single, ofCount_single]

theorem supportedOn_ofCount {c : Configuration S →₀ ℕ} {P : Configuration S → Prop}
    (h : ∀ D ∈ c.support, P D) : (ofCount c).SupportedOn P := fun E hE =>
  h E (Finsupp.mem_support_iff.2 fun h' => hE (by rw [ofCount_apply, h', Nat.cast_zero]))

/-- **The expectation on `A`** of a series at 1 (Paper III at main 0e8f3800, Section 8, before
Definition 8.1): `E_A[Z] = ∑_K Z(K) ∑_M K⟨M⟩`, over the complete solvable matchings `M` on `A`
of each configuration `K`. -/
noncomputable def expect (A : Set S) (Z : CfgSeries S) : CfgSeries S :=
  ∑' K, Z K • ofCount (expectCount A K)

theorem expect_apply (A : Set S) (Z : CfgSeries S) (D : Configuration S) :
    expect A Z D = ∑' K, Z K * (expectCount A K D : ℝ≥0∞) := by
  rw [expect, tsum_apply]
  rfl

theorem expect_single (A : Set S) (K : Configuration S) (w : ℝ≥0∞) :
    expect A (single K w) = w • ofCount (expectCount A K) := by
  rw [expect, tsum_eq_single K fun K' hK' => by rw [single_apply_of_ne hK', zero_smul],
    single_apply_self]

/-- The expectation keeps all sums. -/
theorem expect_tsum {ι : Type*} (A : Set S) (f : ι → CfgSeries S) :
    expect A (∑' i, f i) = ∑' i, expect A (f i) := by
  simp only [expect, tsum_apply, tsum_smul_left]
  exact tsum_comm _

theorem expect_smul (A : Set S) (c : ℝ≥0∞) (Z : CfgSeries S) :
    expect A (c • Z) = c • expect A Z := by
  simp only [expect, smul_apply, ← tsum_smul, smul_smul]

theorem expect_add (A : Set S) (Z Z' : CfgSeries S) :
    expect A (Z + Z') = expect A Z + expect A Z' := by
  simp only [expect, add_apply, add_smul, tsum_add]

theorem expect_zero (A : Set S) : expect A (0 : CfgSeries S) = 0 := by
  simp [expect]

/-- The expectation on `A`, as an additive map. -/
noncomputable def expectHom (A : Set S) : CfgSeries S →+ CfgSeries S where
  toFun := expect A
  map_zero' := expect_zero A
  map_add' := expect_add A

theorem expect_ofCount (B : Set S) (c : Configuration S →₀ ℕ) :
    expect B (ofCount c) = ofCount (c.sum fun D n => n • expectCount B D) := by
  conv_lhs => rw [← Finsupp.sum_single c]
  rw [map_finsuppSum, map_finsuppSum]
  show expectHom B (c.sum fun D n => ofCount (Finsupp.single D n)) = _
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun D _ => ?_
  rw [ofCount_single, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
  exact expect_single B D (c D)

/-- **(E2)**, for all `A` and `B`: `E_B[E_A[Z]] = E_{A ∪ B}[Z]`. -/
theorem expect_expect (A B : Set S) (Z : CfgSeries S) :
    expect B (expect A Z) = expect (A ∪ B) Z := by
  rw [show expect A Z = ∑' K, Z K • ofCount (expectCount A K) from rfl, expect_tsum]
  refine tsum_congr fun K => ?_
  rw [expect_smul, expect_ofCount, ← expectCount_union]

/-- `E_∅[Z] = Z`. -/
theorem expect_empty (Z : CfgSeries S) : expect ∅ Z = Z := by
  conv_rhs => rw [← tsum_single Z]
  refine tsum_congr fun K => ?_
  rw [expectCount_empty, ofCount_single, Nat.cast_one]

/-- **(E1)**: `E_A[F · G] = F · E_A[G]` when `F` has no literal on `A`. -/
theorem expect_mul_of_supportedOn {A : Set S} {F : CfgSeries S}
    (hF : F.SupportedOn (Configuration.Free A)) (G : CfgSeries S) :
    expect A (F * G) = F * expect A G := by
  have key : ∀ K K', (F K * G K') • ofCount (expectCount A (K * K')) =
      (F K * G K') • (single K 1 * ofCount (expectCount A K')) := by
    intro K K'
    by_cases hK : F K = 0
    · simp [hK]
    · rw [expectCount_mul_of_free (hF K hK), ofCount_mapDomain_mul]
  rw [mul_eq_tsum, expect_tsum]
  simp only [expect_tsum, expect_smul, expect_single, one_smul, key]
  conv_rhs => rw [← tsum_single F, expect, tsum_mul]
  refine tsum_congr fun K => ?_
  rw [mul_tsum]
  refine tsum_congr fun K' => ?_
  rw [smul_mul_smul_comm]

theorem exists_of_expect_ne_zero {A : Set S} {Z : CfgSeries S} {D : Configuration S}
    (h : expect A Z D ≠ 0) : ∃ K, Z K ≠ 0 ∧ D ∈ (expectCount A K).support := by
  rw [expect_apply] at h
  obtain ⟨K, hK⟩ := not_forall.1 (mt tsum_eq_zero_iff.2 h)
  refine ⟨K, left_ne_zero_of_mul hK, Finsupp.mem_support_iff.2 fun h' => ?_⟩
  rw [h', Nat.cast_zero, mul_zero] at hK
  exact hK rfl

/-- The expectation on `A` has no literal on `A`. -/
theorem supportedOn_expect_free (A : Set S) (Z : CfgSeries S) :
    (expect A Z).SupportedOn (Configuration.Free A) := fun _ hD => by
  obtain ⟨K, -, hD⟩ := exists_of_expect_ne_zero hD
  exact free_of_mem_support_expectCount hD

/-- The heads of the expectation are heads of the series. -/
theorem SupportedOn.expect_heads {A : Set S} {Z : CfgSeries S} {H : Set (Sign × S)}
    (hZ : Z.SupportedOn fun K => K.heads ⊆ H) :
    (expect A Z).SupportedOn fun D => D.heads ⊆ H := fun _ hD => by
  obtain ⟨K, hK, hD⟩ := exists_of_expect_ne_zero hD
  exact (heads_subset_of_mem_support_expectCount hD).trans (hZ K hK)

/-- A literal-free part stays literal-free: the expectation on `A` of a series without literals on
`B` has none on `B`. -/
theorem SupportedOn.expect_free {A B : Set S} {Z : CfgSeries S}
    (hZ : Z.SupportedOn (Configuration.Free B)) : (expect A Z).SupportedOn (Configuration.Free B) :=
  fun _ hD => by
  obtain ⟨K, hK, hD⟩ := exists_of_expect_ne_zero hD
  have hKB := Configuration.free_iff_heads.1 (hZ K hK)
  exact Configuration.free_iff_heads.2 fun p hp =>
    hKB p (heads_subset_of_mem_support_expectCount hD hp)

theorem SupportedOn.expect_sorted {α Γ : Type u} {A : Set (α ⊕ Γ)} {Z : CfgSeries (α ⊕ Γ)}
    (hZ : Z.SupportedOn Configuration.Sorted) : (expect A Z).SupportedOn Configuration.Sorted :=
  fun _ hD => by
  obtain ⟨K, hK, hD⟩ := exists_of_expect_ne_zero hD
  exact sorted_of_mem_support_expectCount (hZ K hK) hD

/-- **The expectation along injective maps of symbols**: the image of `E_A[Z]` is the expectation
of the image on the image of `A`. -/
theorem pushforward_expect {φ ψ : S → S'} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) (A : Set S) (Z : CfgSeries S) :
    pushforward (Configuration.mapSymbols φ ψ) (expect A Z) =
      expect (φ '' A) (pushforward (Configuration.mapSymbols φ ψ) Z) := by
  conv_rhs => rw [← tsum_single Z]
  rw [expect, pushforward_tsum, pushforward_tsum, expect_tsum]
  refine tsum_congr fun K => ?_
  rw [pushforward_smul, pushforward_smul, pushforward_ofCount, expect_smul, pushforward_single,
    expect_single, one_smul, expectCount_mapSymbols hφ hψ]

end CfgSeries

end Contraction.AtOne
