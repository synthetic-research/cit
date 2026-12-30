import TranscendentalSyntaxMathlib.ContractionSystems.ClassSeries
import TranscendentalSyntaxMathlib.ContractionSystems.OrderTwoOperators

/-!
# The laws of staging

Paper II (Algebra) at main 0e8f3800, Corollary 5.9, *The laws of staging* (ALG-049), in a linear
contraction system (Definition 3.1, ALG-013) that satisfies (C1), (C2) and (C4), over a field of
characteristic `0`, with infinitely many positions, so that the configuration algebra `Λ(𝕂)` is an
algebra and has series. Fix a requirement set `R` and a set of types `L`. `Sym_free` and `Sym_cov`
are `FreeSymbol L R` and `CoveredSymbol L R` (`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`),
and `E_f := E_{{f},R}`.

* (1) `coefficientwise_algebraMultiplicityExpectation_eq_of`: if `m_f = m'_f` on `Sym_free` and
  `|m|` and `|m'|` have the same symbols in `Sym_cov`, then `E_{m,R} = E_{m',R}` on `Λ_L[[z]]`;
  under (R), only then (`coefficientwise_algebraMultiplicityExpectation_eq_iff`). The operators
  `E_{m,R}` on `Λ_L[[z]]` are `stagingOperator`, and `stagingHom` is `m ↦ E_{m,R}`, a homomorphism
  from the multiplicities under addition by Theorem 5.7; its values commute
  (`stagingHom_commute`, `mrange_stagingHom_mul_comm`). `StagingMonoid L R` is
  `ℕ^{Sym_free} × {0, 1}^{Sym_cov}`, with addition on `ℕ` and the maximum on `{0, 1}`, and under
  (R) `stagingEquiv` is an isomorphism from the monoid of the operators `E_{m,R}` on `Λ_L[[z]]`
  onto it, with `E_{m,R} ↦ ((m_f)_{f ∈ Sym_free}, (min(m_f, 1))_{f ∈ Sym_cov})`
  (`stagingEquiv_apply`).
* (2) `stagingComposite w` is the composite of the `E_f` along a word `w` in the symbols. The
  composites are the `E_{m,R}` with `m` of finite support (`range_stagingComposite`). `StagingLaw`
  is the three laws `E_f E_g = E_g E_f`, `E_f E_f = E_f` for `f ∈ Sym_cov` and `E_f = id` for `f`
  in neither set; an identity between two composites that follows from them (in the congruence
  that they generate) holds on `Λ_L[[z]]` (`stagingComposite_eq_of_conGen`), and under (R) every
  identity that holds there follows from them (`conGen_of_stagingComposite_eq`,
  `stagingComposite_eq_iff`).
* (3) `coefficientwise_algebraExpectation_tower`: `E_{B',R} E_{B,R} = E_{B ∪ B',R}` on
  `Λ_L[[z]]` if `L` is in the covering regime for `B ∩ B'` and `R`; under (R), only then
  (`coefficientwise_algebraExpectation_tower_iff`).

Items (1) and (3) are first proved on `Λ_L` (`algebraMultiplicityExpectation_eq_of`,
`algebraMultiplicityExpectation_eq_iff`, `algebraExpectation_tower`,
`algebraExpectation_tower_iff`), from their forms on the formal combinations of classes
(`classMultiplicityExpectation_eq_of`, `classMultiplicityExpectation_eq_iff`,
`classExpectation_tower`, `classExpectation_tower_iff`), and passed to the series by
`coefficientwise_eq_iff`. The closing sentence, for stellar resolution without labels, is in
`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ListStagingLaws.lean`.

The package declarations used are `LinearContractionSystem` with `TypesKept`, `Natural`,
`Staged` and `Realised` (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`);
`FreeSymbol`, `CoveredSymbol`, `Covering`, `classMultiplicityExpectation_eq_of`,
`classMultiplicityExpectation_eq_iff`, `classExpectation_tower` and `classExpectation_tower_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`); `ClassAlgebra`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `algebraExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/RequiredPositionSeries.lean`); `seriesIn`,
`coefficientwise_eq_iff`, `coefficientwise_mem_seriesIn`, `typedAlgebra`, `toAlgebraEnd`,
`toAlgebraEnd_eq_iff`, `toAlgebraEnd_mul`, `algebraMultiplicityExpectation` and their lemmas
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassSeries.lean`); `coefficientwiseLinear`
(`TranscendentalSyntaxMathlib/ContractionSystems/OrderTwoOperators.lean`); and
`MultiplicityOperators.indicator` and `MultiplicityOperators.coefficientwise_mul`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`). No core declaration
is used.
-/

namespace Contraction

open PowerSeries MultiplicityOperators

/-! ## Words in the symbols -/

section Words

variable {Sym : Type*}

theorem indicator_singleton_of_ne {f g : Sym} (h : g ≠ f) : indicator {f} g = 0 := by
  simp [indicator, h]

theorem indicator_singleton_self (f : Sym) : indicator {f} f = 1 := by
  simp [indicator]

/-- The multiplicity of a word in the symbols: the number of times each symbol occurs in it. -/
noncomputable def wordMultiplicity : FreeMonoid Sym →* Multiplicative (Sym → ℕ) :=
  FreeMonoid.lift fun f => Multiplicative.ofAdd (indicator {f})

theorem wordMultiplicity_of (f : Sym) :
    wordMultiplicity (FreeMonoid.of f) = Multiplicative.ofAdd (indicator {f}) :=
  FreeMonoid.lift_eval_of _ f

theorem toAdd_wordMultiplicity [DecidableEq Sym] (w : FreeMonoid Sym) (f : Sym) :
    Multiplicative.toAdd (wordMultiplicity w) f = w.toList.count f := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul a w ih =>
    rw [map_mul, toAdd_mul, Pi.add_apply, ih, wordMultiplicity_of, FreeMonoid.toList_of_mul,
      List.count_cons, add_comm]
    by_cases h : a = f
    · subst h
      simp [indicator_singleton_self]
    · simp [indicator_singleton_of_ne (Ne.symm h), h]

/-- The multiplicity of a word has finite support. -/
theorem finite_support_wordMultiplicity (w : FreeMonoid Sym) :
    (Function.support (Multiplicative.toAdd (wordMultiplicity w))).Finite := by
  classical
  refine (List.finite_toSet w.toList).subset fun f hf => ?_
  rw [Function.mem_support, toAdd_wordMultiplicity] at hf
  exact List.count_pos_iff.1 (Nat.pos_of_ne_zero hf)

/-- Every multiplicity of finite support is that of a word. -/
theorem exists_wordMultiplicity_eq (m : Sym → ℕ) (hm : (Function.support m).Finite) :
    ∃ w : FreeMonoid Sym, wordMultiplicity w = Multiplicative.ofAdd m := by
  classical
  refine ⟨FreeMonoid.ofList (hm.toFinset.toList.flatMap fun f => List.replicate (m f) f), ?_⟩
  apply Multiplicative.toAdd.injective
  funext g
  rw [toAdd_wordMultiplicity, FreeMonoid.toList_ofList, List.count_flatMap, Finset.sum_map_toList,
    toAdd_ofAdd]
  simp only [Function.comp_apply, List.count_replicate, beq_iff_eq]
  rw [Finset.sum_ite_eq' hm.toFinset g m]
  split_ifs with h
  · rfl
  · rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at h
    exact h.symm

end Words

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## (1) and (3) on the configuration algebra -/

/-- **Corollary 5.9(1), sufficiency, on `Λ_L`** (ALG-049): under (C1), if `m_f = m'_f` for every
`f ∈ Sym_free` and `|m|` and `|m'|` have the same symbols in `Sym_cov`, then `E_{m,R} = E_{m',R}`
on `Λ_L`. -/
theorem algebraMultiplicityExpectation_eq_of (h1 : K.TypesKept) {L R : Set Ty} {m m' : Sym → ℕ}
    (hfree : ∀ f, K.FreeSymbol L R f → m f = m' f)
    (hcov : ∀ f, K.CoveredSymbol L R f → (m f = 0 ↔ m' f = 0)) {x : K.ClassAlgebra}
    (hx : x ∈ K.typedAlgebra L) :
    K.algebraMultiplicityExpectation R m x = K.algebraMultiplicityExpectation R m' x :=
  K.toAlgebraEnd_eq_iff.2 (fun _ hg => K.classMultiplicityExpectation_eq_of h1 hfree hcov hg) x hx

/-- **Corollary 5.9(1) on `Λ_L`** (ALG-049): under (C1), (C2) and (R), over a field of
characteristic `0`, `E_{m,R} = E_{m',R}` on `Λ_L` exactly when `m_f = m'_f` for every
`f ∈ Sym_free` and `|m|` and `|m'|` have the same symbols in `Sym_cov`. -/
theorem algebraMultiplicityExpectation_eq_iff [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (hR : K.Realised) {L R : Set Ty} {m m' : Sym → ℕ} :
    (∀ x ∈ K.typedAlgebra L,
      K.algebraMultiplicityExpectation R m x = K.algebraMultiplicityExpectation R m' x) ↔
      (∀ f, K.FreeSymbol L R f → m f = m' f) ∧
        ∀ f, K.CoveredSymbol L R f → (m f = 0 ↔ m' f = 0) :=
  K.toAlgebraEnd_eq_iff.trans (K.classMultiplicityExpectation_eq_iff h1 h2 hR)

/-- **Corollary 5.9(3), sufficiency, on `Λ_L`** (ALG-049), *the tower*: under (C1), (C2) and
(C4), over a field of characteristic `0`, `E_{B',R} E_{B,R} = E_{B ∪ B',R}` on `Λ_L` if `L` is in
the covering regime for `B ∩ B'` and `R`. -/
theorem algebraExpectation_tower [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) {L R : Set Ty} {B B' : Set Sym} (hL : K.Covering L (B ∩ B') R)
    {x : K.ClassAlgebra} (hx : x ∈ K.typedAlgebra L) :
    K.algebraExpectation R B' (K.algebraExpectation R B x) = K.algebraExpectation R (B ∪ B') x :=
  (K.toAlgebraEnd_eq_iff (T := K.classExpectation R (B'.indicator 1) B' *
      K.classExpectation R (B.indicator 1) B)).2
    (fun _ hg => K.classExpectation_tower h1 h2 h4 hL hg) x hx

/-- **Corollary 5.9(3) on `Λ_L`** (ALG-049), *the tower*: under (C1), (C2), (C4) and (R), over a
field of characteristic `0`, `E_{B',R} E_{B,R} = E_{B ∪ B',R}` on `Λ_L` exactly when `L` is in the
covering regime for `B ∩ B'` and `R`. -/
theorem algebraExpectation_tower_iff [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (hR : K.Realised) {L R : Set Ty} {B B' : Set Sym} :
    (∀ x ∈ K.typedAlgebra L,
      K.algebraExpectation R B' (K.algebraExpectation R B x) =
        K.algebraExpectation R (B ∪ B') x) ↔
      K.Covering L (B ∩ B') R :=
  (K.toAlgebraEnd_eq_iff (T := K.classExpectation R (B'.indicator 1) B' *
      K.classExpectation R (B.indicator 1) B)).trans (K.classExpectation_tower_iff h1 h2 h4 hR)

/-! ## The monoid `ℕ^{Sym_free} × {0, 1}^{Sym_cov}` -/

/-- `ℕ^{Sym_free} × {0, 1}^{Sym_cov}` (Corollary 5.9(1), ALG-049): a count on each symbol of
`Sym_free`, under addition, and a bit on each symbol of `Sym_cov`, under the maximum. -/
@[ext] structure StagingMonoid (L R : Set Ty) where
  /-- The count on each symbol of `Sym_free`. -/
  free : {f // K.FreeSymbol L R f} → ℕ
  /-- The bit on each symbol of `Sym_cov`. -/
  covered : {f // K.CoveredSymbol L R f} → Fin 2

namespace StagingMonoid

variable {K} {L R : Set Ty}

instance : CommMonoid (K.StagingMonoid L R) where
  mul a b := ⟨a.free + b.free, fun f => max (a.covered f) (b.covered f)⟩
  one := ⟨0, fun _ => 0⟩
  mul_assoc a b c := StagingMonoid.ext (add_assoc _ _ _) (funext fun _ => max_assoc _ _ _)
  one_mul a := StagingMonoid.ext (zero_add _) (funext fun _ => max_eq_right (Fin.zero_le _))
  mul_one a := StagingMonoid.ext (add_zero _) (funext fun _ => max_eq_left (Fin.zero_le _))
  mul_comm a b := StagingMonoid.ext (add_comm _ _) (funext fun _ => max_comm _ _)

theorem free_mul (a b : K.StagingMonoid L R) : (a * b).free = a.free + b.free :=
  rfl

theorem covered_mul (a b : K.StagingMonoid L R) (f : {f // K.CoveredSymbol L R f}) :
    (a * b).covered f = max (a.covered f) (b.covered f) :=
  rfl

theorem free_one : (1 : K.StagingMonoid L R).free = 0 :=
  rfl

theorem covered_one (f : {f // K.CoveredSymbol L R f}) : (1 : K.StagingMonoid L R).covered f = 0 :=
  rfl

end StagingMonoid

/-- `m ↦ ((m_f)_{f ∈ Sym_free}, (min(m_f, 1))_{f ∈ Sym_cov})`. -/
def stagingInvariant (L R : Set Ty) : Multiplicative (Sym → ℕ) →* K.StagingMonoid L R where
  toFun m := ⟨fun f => Multiplicative.toAdd m f.1,
    fun f => ⟨min (Multiplicative.toAdd m f.1) 1, by omega⟩⟩
  map_one' := StagingMonoid.ext rfl (funext fun _ => rfl)
  map_mul' m m' := StagingMonoid.ext rfl (funext fun f => Fin.ext (by
    change min (Multiplicative.toAdd m f.1 + Multiplicative.toAdd m' f.1) 1 =
      ((max _ _ : Fin 2) : ℕ)
    rw [Fin.val_max]
    change _ = max (min (Multiplicative.toAdd m f.1) 1) (min (Multiplicative.toAdd m' f.1) 1)
    omega))

@[simp] theorem free_stagingInvariant (L R : Set Ty) (m : Sym → ℕ)
    (f : {f // K.FreeSymbol L R f}) :
    (K.stagingInvariant L R (Multiplicative.ofAdd m)).free f = m f.1 :=
  rfl

@[simp] theorem covered_stagingInvariant (L R : Set Ty) (m : Sym → ℕ)
    (f : {f // K.CoveredSymbol L R f}) :
    ((K.stagingInvariant L R (Multiplicative.ofAdd m)).covered f : ℕ) = min (m f.1) 1 :=
  rfl

theorem stagingInvariant_surjective (L R : Set Ty) :
    Function.Surjective (K.stagingInvariant L R) := by
  classical
  intro s
  refine ⟨Multiplicative.ofAdd fun f => if h : K.FreeSymbol L R f then s.free ⟨f, h⟩ else
    if h' : K.CoveredSymbol L R f then (s.covered ⟨f, h'⟩ : ℕ) else 0, ?_⟩
  ext ⟨f, hf⟩
  · simp [hf]
  · have hlt := (s.covered ⟨f, hf⟩).isLt
    rw [covered_stagingInvariant]
    simp only [hf.1, hf, ↓reduceDIte]
    omega

theorem stagingInvariant_eq_iff (L R : Set Ty) (m m' : Multiplicative (Sym → ℕ)) :
    K.stagingInvariant L R m = K.stagingInvariant L R m' ↔
      (∀ f, K.FreeSymbol L R f → Multiplicative.toAdd m f = Multiplicative.toAdd m' f) ∧
        ∀ f, K.CoveredSymbol L R f →
          (Multiplicative.toAdd m f = 0 ↔ Multiplicative.toAdd m' f = 0) := by
  rw [StagingMonoid.ext_iff, funext_iff, funext_iff]
  refine and_congr ⟨fun h f hf => h ⟨f, hf⟩, fun h f => h f.1 f.2⟩ ⟨fun h f hf => ?_, fun h f => ?_⟩
  · have h' := congrArg Fin.val (h ⟨f, hf⟩)
    change min (Multiplicative.toAdd m f) 1 = min (Multiplicative.toAdd m' f) 1 at h'
    omega
  · apply Fin.ext
    change min (Multiplicative.toAdd m f.1) 1 = min (Multiplicative.toAdd m' f.1) 1
    have := h f.1 f.2
    omega

/-! ## The laws of staging on words -/

/-- The laws of staging (Corollary 5.9(2), ALG-049), on words in the symbols:
`E_f E_g = E_g E_f`, `E_f E_f = E_f` for `f ∈ Sym_cov`, and `E_f = id` for `f` in neither
`Sym_free` nor `Sym_cov`. -/
inductive StagingLaw (L R : Set Ty) : FreeMonoid Sym → FreeMonoid Sym → Prop
  | comm (f g : Sym) :
      StagingLaw L R (FreeMonoid.of f * FreeMonoid.of g) (FreeMonoid.of g * FreeMonoid.of f)
  | idem {f : Sym} (hf : K.CoveredSymbol L R f) :
      StagingLaw L R (FreeMonoid.of f * FreeMonoid.of f) (FreeMonoid.of f)
  | trivial {f : Sym} (hfree : ¬ K.FreeSymbol L R f) (hcov : ¬ K.CoveredSymbol L R f) :
      StagingLaw L R (FreeMonoid.of f) 1

section Laws

variable {L R : Set Ty}

theorem conGen_of_perm {l l' : List Sym} (h : l.Perm l') :
    conGen (K.StagingLaw L R) (FreeMonoid.ofList l) (FreeMonoid.ofList l') := by
  induction h with
  | nil => exact (conGen _).refl _
  | cons x _ ih =>
    simp only [FreeMonoid.ofList_cons]
    exact (conGen _).mul ((conGen _).refl _) ih
  | swap x y l =>
    simp only [FreeMonoid.ofList_cons]
    rw [← mul_assoc, ← mul_assoc]
    exact (conGen _).mul (ConGen.Rel.of _ _ (StagingLaw.comm y x)) ((conGen _).refl _)
  | trans _ _ ih ih' => exact (conGen _).trans ih ih'

theorem conGen_append {l₁ l₂ l₁' l₂' : List Sym}
    (h : conGen (K.StagingLaw L R) (FreeMonoid.ofList l₁) (FreeMonoid.ofList l₁'))
    (h' : conGen (K.StagingLaw L R) (FreeMonoid.ofList l₂) (FreeMonoid.ofList l₂')) :
    conGen (K.StagingLaw L R) (FreeMonoid.ofList (l₁ ++ l₂)) (FreeMonoid.ofList (l₁' ++ l₂')) := by
  rw [FreeMonoid.ofList_append, FreeMonoid.ofList_append]
  exact (conGen _).mul h h'

/-- A word in symbols in neither `Sym_free` nor `Sym_cov` is the empty word, by the laws. -/
theorem conGen_one_of_forall {l : List Sym}
    (hl : ∀ f ∈ l, ¬ K.FreeSymbol L R f ∧ ¬ K.CoveredSymbol L R f) :
    conGen (K.StagingLaw L R) (FreeMonoid.ofList l) 1 := by
  induction l with
  | nil => exact (conGen _).refl _
  | cons a t ih =>
    have ha := hl a List.mem_cons_self
    rw [FreeMonoid.ofList_cons, ← mul_one (1 : FreeMonoid Sym)]
    exact (conGen _).mul (ConGen.Rel.of _ _ (StagingLaw.trivial ha.1 ha.2))
      (ih fun f hf => hl f (List.mem_cons_of_mem a hf))

/-- A word in symbols of `Sym_cov` is, by the laws, the word of its distinct symbols. -/
theorem conGen_dedup [DecidableEq Sym] {l : List Sym} (hl : ∀ f ∈ l, K.CoveredSymbol L R f) :
    conGen (K.StagingLaw L R) (FreeMonoid.ofList l) (FreeMonoid.ofList l.dedup) := by
  induction l with
  | nil => exact (conGen _).refl _
  | cons a t ih =>
    have ih' := ih fun f hf => hl f (List.mem_cons_of_mem a hf)
    by_cases ha : a ∈ t
    · rw [List.dedup_cons_of_mem ha]
      refine (conGen _).trans ?_ ih'
      have hp : t.Perm (a :: t.erase a) := List.perm_cons_erase ha
      refine (conGen _).trans (K.conGen_of_perm (List.Perm.cons a hp)) ?_
      refine (conGen _).trans ?_ (K.conGen_of_perm hp.symm)
      simp only [FreeMonoid.ofList_cons]
      rw [← mul_assoc]
      exact (conGen _).mul (ConGen.Rel.of _ _ (StagingLaw.idem (hl a List.mem_cons_self)))
        ((conGen _).refl _)
    · rw [List.dedup_cons_of_notMem ha, FreeMonoid.ofList_cons, FreeMonoid.ofList_cons]
      exact (conGen _).mul ((conGen _).refl _) ih'

omit [DecidableEq Pos] [MulAction (Equiv.Perm Pos) Conf] in
theorem count_filter_eq_ite [DecidableEq Sym] (p : Sym → Bool) (l : List Sym) (a : Sym) :
    (l.filter p).count a = if p a then l.count a else 0 := by
  split_ifs with h
  · exact List.count_filter h
  · exact List.count_eq_zero.2 fun ha => h (List.mem_filter.1 ha).2

open Classical in
/-- The normal form of a word for the laws: its letters in `Sym_free`, then the distinct letters
in `Sym_cov`. -/
noncomputable def stagingNormalForm (L R : Set Ty) (l : List Sym) : List Sym :=
  l.filter (fun f => decide (K.FreeSymbol L R f)) ++
    (l.filter fun f => decide (K.CoveredSymbol L R f)).dedup

open Classical in
/-- Every word is its normal form, by the laws. -/
theorem conGen_stagingNormalForm (l : List Sym) :
    conGen (K.StagingLaw L R) (FreeMonoid.ofList l)
      (FreeMonoid.ofList (K.stagingNormalForm L R l)) := by
  set p : Sym → Bool := fun f => decide (K.FreeSymbol L R f)
  set q : Sym → Bool := fun f => decide (K.CoveredSymbol L R f)
  set r : Sym → Bool := fun f => decide (¬ K.FreeSymbol L R f ∧ ¬ K.CoveredSymbol L R f)
  have hperm : l.Perm (l.filter p ++ (l.filter q ++ l.filter r)) := by
    rw [List.perm_iff_count]
    intro a
    rw [List.count_append, List.count_append, count_filter_eq_ite, count_filter_eq_ite,
      count_filter_eq_ite]
    by_cases hf : K.FreeSymbol L R a
    · have hc : ¬ K.CoveredSymbol L R a := fun h => h.1 hf
      simp [p, q, r, hf, hc]
    · by_cases hc : K.CoveredSymbol L R a
      · simp [p, q, r, hf, hc]
      · simp [p, q, r, hf, hc]
  refine (conGen _).trans (K.conGen_of_perm hperm) ?_
  rw [stagingNormalForm, ← List.append_nil (l.filter q).dedup]
  refine K.conGen_append ((conGen _).refl _) (K.conGen_append ?_ ?_)
  · exact K.conGen_dedup fun f hf => of_decide_eq_true (List.mem_filter.1 hf).2
  · rw [FreeMonoid.ofList_nil]
    exact K.conGen_one_of_forall fun f hf => of_decide_eq_true (List.mem_filter.1 hf).2

open Classical in
/-- Two words that agree on `Sym_free` and have the same letters in `Sym_cov` have normal forms
that are permutations of each other. -/
theorem stagingNormalForm_perm {l l' : List Sym}
    (hfree : ∀ f, K.FreeSymbol L R f → l.count f = l'.count f)
    (hcov : ∀ f, K.CoveredSymbol L R f → (l.count f = 0 ↔ l'.count f = 0)) :
    (K.stagingNormalForm L R l).Perm (K.stagingNormalForm L R l') := by
  refine List.Perm.append ?_ ?_
  · rw [List.perm_iff_count]
    intro a
    rw [count_filter_eq_ite, count_filter_eq_ite]
    by_cases hf : K.FreeSymbol L R a
    · simp [hf, hfree a hf]
    · simp [hf]
  · refine (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_dedup _)).2 fun a => ?_
    rw [List.mem_dedup, List.mem_dedup, List.mem_filter, List.mem_filter, decide_eq_true_iff]
    by_cases hc : K.CoveredSymbol L R a
    · have h := hcov a hc
      rw [← List.count_pos_iff, ← List.count_pos_iff]
      simp only [hc, and_true]
      omega
    · simp [hc]

/-- Two words that agree on `Sym_free` and have the same letters in `Sym_cov` are equal by the
laws. -/
theorem conGen_of_count {w w' : FreeMonoid Sym} [DecidableEq Sym]
    (hfree : ∀ f, K.FreeSymbol L R f → w.toList.count f = w'.toList.count f)
    (hcov : ∀ f, K.CoveredSymbol L R f → (w.toList.count f = 0 ↔ w'.toList.count f = 0)) :
    conGen (K.StagingLaw L R) w w' := by
  have hw := K.conGen_stagingNormalForm (L := L) (R := R) w.toList
  have hw' := K.conGen_stagingNormalForm (L := L) (R := R) w'.toList
  rw [FreeMonoid.ofList_toList] at hw hw'
  have hp := K.stagingNormalForm_perm (L := L) (R := R) (l := w.toList) (l' := w'.toList)
    (fun f hf => by convert hfree f hf) (fun f hf => by convert hcov f hf)
  exact (conGen _).trans hw ((conGen _).trans (K.conGen_of_perm hp) ((conGen _).symm hw'))

end Laws

/-! ## (1) and (3) on the series -/

variable [Infinite Pos]

/-- **Corollary 5.9(1), sufficiency** (Paper II at main 0e8f3800, ALG-049): in a linear
contraction system that satisfies (C1), with infinitely many positions, if `m_f = m'_f` for every
`f ∈ Sym_free` and `|m|` and `|m'|` have the same symbols in `Sym_cov`, then `E_{m,R} = E_{m',R}`
on `Λ_L[[z]]`. -/
theorem coefficientwise_algebraMultiplicityExpectation_eq_of (h1 : K.TypesKept) {L R : Set Ty}
    {m m' : Sym → ℕ} (hfree : ∀ f, K.FreeSymbol L R f → m f = m' f)
    (hcov : ∀ f, K.CoveredSymbol L R f → (m f = 0 ↔ m' f = 0)) {F : PowerSeries K.ClassAlgebra}
    (hF : F ∈ seriesIn (K.typedAlgebra L)) :
    coefficientwise (K.algebraMultiplicityExpectation R m) F =
      coefficientwise (K.algebraMultiplicityExpectation R m') F :=
  coefficientwise_eq_iff.2 (fun _ hx => K.algebraMultiplicityExpectation_eq_of h1 hfree hcov hx) F
    hF

/-- **Corollary 5.9(1)** (Paper II at main 0e8f3800, ALG-049): in a linear contraction system
that satisfies (C1), (C2) and (R), over a field of characteristic `0`, with infinitely many
positions, `E_{m,R} = E_{m',R}` on `Λ_L[[z]]` exactly when `m_f = m'_f` for every
`f ∈ Sym_free` and `|m|` and `|m'|` have the same symbols in `Sym_cov`. -/
theorem coefficientwise_algebraMultiplicityExpectation_eq_iff [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (hR : K.Realised) {L R : Set Ty} {m m' : Sym → ℕ} :
    (∀ F ∈ seriesIn (K.typedAlgebra L),
      coefficientwise (K.algebraMultiplicityExpectation R m) F =
        coefficientwise (K.algebraMultiplicityExpectation R m') F) ↔
      (∀ f, K.FreeSymbol L R f → m f = m' f) ∧
        ∀ f, K.CoveredSymbol L R f → (m f = 0 ↔ m' f = 0) :=
  coefficientwise_eq_iff.trans (K.algebraMultiplicityExpectation_eq_iff h1 h2 hR)

/-- **Corollary 5.9(3), sufficiency** (Paper II at main 0e8f3800, ALG-049), *the tower*: in a
linear contraction system that satisfies (C1), (C2) and (C4), over a field of characteristic `0`,
with infinitely many positions, `E_{B',R} E_{B,R} = E_{B ∪ B',R}` on `Λ_L[[z]]` if `L` is in the
covering regime for `B ∩ B'` and `R`. -/
theorem coefficientwise_algebraExpectation_tower [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) {L R : Set Ty} {B B' : Set Sym}
    (hL : K.Covering L (B ∩ B') R) {F : PowerSeries K.ClassAlgebra}
    (hF : F ∈ seriesIn (K.typedAlgebra L)) :
    coefficientwise (K.algebraExpectation R B') (coefficientwise (K.algebraExpectation R B) F) =
      coefficientwise (K.algebraExpectation R (B ∪ B')) F := by
  rw [← coefficientwise_mul]
  exact coefficientwise_eq_iff.2 (fun _ hx => K.algebraExpectation_tower h1 h2 h4 hL hx) F hF

/-- **Corollary 5.9(3)** (Paper II at main 0e8f3800, ALG-049), *the tower*: in a linear
contraction system that satisfies (C1), (C2), (C4) and (R), over a field of characteristic `0`,
with infinitely many positions, `E_{B',R} E_{B,R} = E_{B ∪ B',R}` on `Λ_L[[z]]` exactly when `L`
is in the covering regime for `B ∩ B'` and `R`. -/
theorem coefficientwise_algebraExpectation_tower_iff [CharZero k] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) (hR : K.Realised) {L R : Set Ty} {B B' : Set Sym} :
    (∀ F ∈ seriesIn (K.typedAlgebra L),
      coefficientwise (K.algebraExpectation R B') (coefficientwise (K.algebraExpectation R B) F) =
        coefficientwise (K.algebraExpectation R (B ∪ B')) F) ↔
      K.Covering L (B ∩ B') R := by
  simp_rw [← coefficientwise_mul]
  exact coefficientwise_eq_iff.trans (K.algebraExpectation_tower_iff h1 h2 h4 hR)

/-! ## (1), the monoid of the operators on `Λ_L[[z]]` -/

/-- `E_{m,R}` on `Λ_L[[z]]`, which it maps into itself under (C1). -/
noncomputable def stagingOperator (h1 : K.TypesKept) (L R : Set Ty) (m : Sym → ℕ) :
    Module.End k (seriesIn (K.typedAlgebra L)) :=
  (coefficientwiseLinear (K.algebraMultiplicityExpectation R m)).restrict fun _ hF =>
    coefficientwise_mem_seriesIn
      (fun _ hx => K.algebraMultiplicityExpectation_mem_typedAlgebra h1 R m hx) hF

theorem coe_stagingOperator_apply (h1 : K.TypesKept) (L R : Set Ty) (m : Sym → ℕ)
    (F : seriesIn (K.typedAlgebra L)) :
    (K.stagingOperator h1 L R m F : PowerSeries K.ClassAlgebra) =
      coefficientwise (K.algebraMultiplicityExpectation R m) F :=
  rfl

/-- On `Λ_L[[z]]`, `E_{1_B,R}` is `E_{B,R}`. -/
theorem coe_stagingOperator_indicator (h1 : K.TypesKept) (L R : Set Ty) (B : Set Sym)
    (F : seriesIn (K.typedAlgebra L)) :
    (K.stagingOperator h1 L R (indicator B) F : PowerSeries K.ClassAlgebra) =
      coefficientwise (K.algebraExpectation R B) F := by
  rw [coe_stagingOperator_apply, algebraMultiplicityExpectation_indicator]

theorem stagingOperator_eq_iff (h1 : K.TypesKept) (L R : Set Ty) (m m' : Sym → ℕ) :
    K.stagingOperator h1 L R m = K.stagingOperator h1 L R m' ↔
      ∀ F ∈ seriesIn (K.typedAlgebra L),
        coefficientwise (K.algebraMultiplicityExpectation R m) F =
          coefficientwise (K.algebraMultiplicityExpectation R m') F := by
  constructor
  · intro h F hF
    exact congrArg (fun T : Module.End k (seriesIn (K.typedAlgebra L)) =>
      (T ⟨F, hF⟩ : PowerSeries K.ClassAlgebra)) h
  · intro h
    exact LinearMap.ext fun F => Subtype.ext (h F F.2)

/-- Two multiplicities that agree on `Sym_free` and have the same symbols in `Sym_cov` have the
same operator on `Λ_L[[z]]` (Corollary 5.9(1), sufficiency). -/
theorem stagingOperator_eq_of (h1 : K.TypesKept) {L R : Set Ty} {m m' : Sym → ℕ}
    (hfree : ∀ f, K.FreeSymbol L R f → m f = m' f)
    (hcov : ∀ f, K.CoveredSymbol L R f → (m f = 0 ↔ m' f = 0)) :
    K.stagingOperator h1 L R m = K.stagingOperator h1 L R m' :=
  (K.stagingOperator_eq_iff h1 L R m m').2 fun _ hF =>
    K.coefficientwise_algebraMultiplicityExpectation_eq_of h1 hfree hcov hF

/-- `m ↦ E_{m,R}` on `Λ_L[[z]]`: by Theorem 5.7 (ALG-047), a homomorphism from the multiplicities
under addition to the operators under composition. -/
noncomputable def stagingHom [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (L R : Set Ty) : Multiplicative (Sym → ℕ) →* Module.End k (seriesIn (K.typedAlgebra L)) where
  toFun m := K.stagingOperator h1 L R (Multiplicative.toAdd m)
  map_one' := LinearMap.ext fun F =>
    Subtype.ext (K.coefficientwise_algebraMultiplicityExpectation_zero h1 h2 h4 R F)
  map_mul' m m' := LinearMap.ext fun F => Subtype.ext (by
    change coefficientwise (K.algebraMultiplicityExpectation R
        (Multiplicative.toAdd m + Multiplicative.toAdd m')) F =
      coefficientwise (K.algebraMultiplicityExpectation R (Multiplicative.toAdd m))
        (coefficientwise (K.algebraMultiplicityExpectation R (Multiplicative.toAdd m')) F)
    rw [K.coefficientwise_algebraMultiplicityExpectation_comp h1 h2 h4, add_comm])

theorem stagingHom_apply [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (L R : Set Ty) (m : Sym → ℕ) :
    K.stagingHom h1 h2 h4 L R (Multiplicative.ofAdd m) = K.stagingOperator h1 L R m :=
  rfl

/-- The operators `E_{m,R}` on `Λ_L[[z]]` commute. -/
theorem stagingHom_commute [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (L R : Set Ty) (m m' : Multiplicative (Sym → ℕ)) :
    Commute (K.stagingHom h1 h2 h4 L R m) (K.stagingHom h1 h2 h4 L R m') := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

/-- **Corollary 5.9(1)** (Paper II at main 0e8f3800, ALG-049): the operators `E_{m,R}` on
`Λ_L[[z]]` form a commutative monoid under composition. -/
theorem mrange_stagingHom_mul_comm [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (L R : Set Ty) (a b : MonoidHom.mrange (K.stagingHom h1 h2 h4 L R)) :
    a * b = b * a := by
  obtain ⟨_, m, rfl⟩ := a
  obtain ⟨_, m', rfl⟩ := b
  exact Subtype.ext (K.stagingHom_commute h1 h2 h4 L R m m').eq

/-- Under (R), two multiplicities have the same operator on `Λ_L[[z]]` exactly when they have the
same invariant (Corollary 5.9(1)). -/
theorem stagingHom_eq_iff [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (hR : K.Realised) (L R : Set Ty) (m m' : Multiplicative (Sym → ℕ)) :
    K.stagingHom h1 h2 h4 L R m = K.stagingHom h1 h2 h4 L R m' ↔
      K.stagingInvariant L R m = K.stagingInvariant L R m' := by
  rw [stagingInvariant_eq_iff, ← K.coefficientwise_algebraMultiplicityExpectation_eq_iff h1 h2 hR]
  exact K.stagingOperator_eq_iff h1 L R _ _

/-- **Corollary 5.9(1), the isomorphism** (Paper II at main 0e8f3800, ALG-049): in a linear
contraction system that satisfies (C1), (C2), (C4) and (R), over a field of characteristic `0`,
with infinitely many positions, the monoid of the operators `E_{m,R}` on `Λ_L[[z]]` under
composition is isomorphic to `ℕ^{Sym_free} × {0, 1}^{Sym_cov}`, by
`E_{m,R} ↦ ((m_f)_{f ∈ Sym_free}, (min(m_f, 1))_{f ∈ Sym_cov})` (`stagingEquiv_apply`). -/
noncomputable def stagingEquiv [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (hR : K.Realised) (L R : Set Ty) :
    MonoidHom.mrange (K.stagingHom h1 h2 h4 L R) ≃* K.StagingMonoid L R :=
  (Con.quotientKerEquivRange (K.stagingHom h1 h2 h4 L R)).symm.trans
    ((Con.congr (MulEquiv.refl _) (Con.ext fun m m' => by
        rw [Con.comap_rel, Con.ker_rel, Con.ker_rel]
        exact K.stagingHom_eq_iff h1 h2 h4 hR L R m m')).trans
      (Con.quotientKerEquivOfSurjective _ (K.stagingInvariant_surjective L R)))

theorem stagingEquiv_apply [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (hR : K.Realised) (L R : Set Ty) (m : Sym → ℕ) :
    K.stagingEquiv h1 h2 h4 hR L R
        ⟨K.stagingHom h1 h2 h4 L R (Multiplicative.ofAdd m),
          MonoidHom.mem_mrange.2 ⟨Multiplicative.ofAdd m, rfl⟩⟩ =
      K.stagingInvariant L R (Multiplicative.ofAdd m) := by
  have h : (Con.quotientKerEquivRange (K.stagingHom h1 h2 h4 L R)).symm
      ⟨K.stagingHom h1 h2 h4 L R (Multiplicative.ofAdd m),
        MonoidHom.mem_mrange.2 ⟨Multiplicative.ofAdd m, rfl⟩⟩ =
      ((Multiplicative.ofAdd m : Multiplicative (Sym → ℕ)) :
        (Con.ker (K.stagingHom h1 h2 h4 L R)).Quotient) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [stagingEquiv, MulEquiv.trans_apply, h, MulEquiv.trans_apply, Con.congr_mk]
  rfl

/-! ## (2), the composites of the `E_f` and the laws -/

/-- `E_{f₁} ⋯ E_{fₙ}` on `Λ_L[[z]]` for a word `f₁ ⋯ fₙ` in the symbols: the composites of the
`E_f`. -/
noncomputable def stagingComposite (h1 : K.TypesKept) (L R : Set Ty) :
    FreeMonoid Sym →* Module.End k (seriesIn (K.typedAlgebra L)) :=
  FreeMonoid.lift fun f => K.stagingOperator h1 L R (indicator {f})

theorem stagingComposite_of (h1 : K.TypesKept) (L R : Set Ty) (f : Sym) :
    K.stagingComposite h1 L R (FreeMonoid.of f) = K.stagingOperator h1 L R (indicator {f}) :=
  FreeMonoid.lift_eval_of _ f

/-- The composite along a word is `E_{m,R}` for the multiplicity `m` of the word. -/
theorem stagingComposite_eq [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (L R : Set Ty) :
    K.stagingComposite h1 L R = (K.stagingHom h1 h2 h4 L R).comp wordMultiplicity :=
  FreeMonoid.hom_eq fun f => by
    rw [stagingComposite_of, MonoidHom.comp_apply, wordMultiplicity_of, stagingHom_apply]

/-- **Corollary 5.9(2), the composites** (Paper II at main 0e8f3800, ALG-049): in a linear
contraction system that satisfies (C1), (C2) and (C4), over a field of characteristic `0`, with
infinitely many positions, the composites of the `E_f` on `Λ_L[[z]]` are the `E_{m,R}` with `m`
of finite support. -/
theorem range_stagingComposite [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (L R : Set Ty) :
    Set.range (K.stagingComposite h1 L R) =
      {T | ∃ m : Sym → ℕ, (Function.support m).Finite ∧
        K.stagingHom h1 h2 h4 L R (Multiplicative.ofAdd m) = T} := by
  ext T
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨Multiplicative.toAdd (wordMultiplicity w), finite_support_wordMultiplicity w, by
      rw [K.stagingComposite_eq h1 h2 h4, MonoidHom.comp_apply, ofAdd_toAdd]⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨w, hw⟩ := exists_wordMultiplicity_eq m hm
    exact ⟨w, by rw [K.stagingComposite_eq h1 h2 h4, MonoidHom.comp_apply, hw]⟩

/-- **Corollary 5.9(2), the laws hold** (Paper II at main 0e8f3800, ALG-049): in a linear
contraction system that satisfies (C1), (C2) and (C4), over a field of characteristic `0`, with
infinitely many positions, every identity between two composites of the `E_f` that follows from
the laws of staging holds on `Λ_L[[z]]`. -/
theorem stagingComposite_eq_of_conGen [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) {L R : Set Ty} {w w' : FreeMonoid Sym} (h : conGen (K.StagingLaw L R) w w') :
    K.stagingComposite h1 L R w = K.stagingComposite h1 L R w' := by
  have hle : conGen (K.StagingLaw L R) ≤ Con.ker (K.stagingComposite h1 L R) := by
    rw [Con.conGen_le]
    intro x y hxy
    rw [Con.ker_rel]
    cases hxy with
    | comm f g =>
      rw [map_mul, map_mul, stagingComposite_of, stagingComposite_of,
        ← K.stagingHom_apply h1 h2 h4, ← K.stagingHom_apply h1 h2 h4]
      exact (K.stagingHom_commute h1 h2 h4 L R _ _).eq
    | @idem f hf =>
      rw [map_mul, stagingComposite_of, ← K.stagingHom_apply h1 h2 h4, ← map_mul, ← ofAdd_add,
        stagingHom_apply]
      refine K.stagingOperator_eq_of h1 (fun g hg => ?_) (fun g _ => ?_)
      · have hgf : g ≠ f := fun h => hf.1 (h ▸ hg)
        simp [indicator_singleton_of_ne hgf]
      · by_cases hgf : g = f
        · subst hgf
          simp [indicator_singleton_self]
        · simp [indicator_singleton_of_ne hgf]
    | @trivial f hfree hcov =>
      rw [map_one, stagingComposite_of, ← map_one (K.stagingHom h1 h2 h4 L R), ← ofAdd_zero,
        stagingHom_apply]
      refine K.stagingOperator_eq_of h1 (fun g hg => ?_) (fun g hg => ?_)
      · have hgf : g ≠ f := fun h => hfree (h ▸ hg)
        simp [indicator_singleton_of_ne hgf]
      · have hgf : g ≠ f := fun h => hcov (h ▸ hg)
        simp [indicator_singleton_of_ne hgf]
  exact hle h

/-- **Corollary 5.9(2), the laws are complete** (Paper II at main 0e8f3800, ALG-049): in a linear
contraction system that satisfies (C1), (C2), (C4) and (R), over a field of characteristic `0`,
with infinitely many positions, every identity between two composites of the `E_f` that holds on
`Λ_L[[z]]` follows from the laws of staging. -/
theorem conGen_of_stagingComposite_eq [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (hR : K.Realised) {L R : Set Ty} {w w' : FreeMonoid Sym}
    (h : K.stagingComposite h1 L R w = K.stagingComposite h1 L R w') :
    conGen (K.StagingLaw L R) w w' := by
  classical
  rw [K.stagingComposite_eq h1 h2 h4, MonoidHom.comp_apply, MonoidHom.comp_apply,
    K.stagingHom_eq_iff h1 h2 h4 hR, stagingInvariant_eq_iff] at h
  simp only [toAdd_wordMultiplicity] at h
  exact K.conGen_of_count h.1 h.2

/-- **Corollary 5.9(2)** (Paper II at main 0e8f3800, ALG-049): under (C1), (C2), (C4) and (R), over
a field of characteristic `0`, with infinitely many positions, an identity between two composites
of the `E_f` holds on `Λ_L[[z]]` exactly when it follows from the laws of staging. -/
theorem stagingComposite_eq_iff [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (hR : K.Realised) {L R : Set Ty} {w w' : FreeMonoid Sym} :
    K.stagingComposite h1 L R w = K.stagingComposite h1 L R w' ↔
      conGen (K.StagingLaw L R) w w' :=
  ⟨K.conGen_of_stagingComposite_eq h1 h2 h4 hR, K.stagingComposite_eq_of_conGen h1 h2 h4⟩

end LinearContractionSystem

end Contraction
