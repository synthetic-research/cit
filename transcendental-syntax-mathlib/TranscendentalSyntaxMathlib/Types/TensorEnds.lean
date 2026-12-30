import TranscendentalSyntaxMathlib.Types.IntervalMonoidal

/-!
# The ends of a tensor

Paper III (Logic) at main 2edd31c7, Proposition 4.13 (LOG-040), over a monoidal category with a
focus on the scalars, for interval types `A_k = ⟨U_k, U'_k⟩`, with `low⟨U, U'⟩ = ⟨U, U⟩` and
`up⟨U, U'⟩ = ⟨U', U'⟩` read through their predicates, the points `U` and the allowed points
`U' = pol(X)` (`Types/Intervals.lean`):

* **(2)**: for every `n ≥ 0` and every bracketing, `A_1 ⊗ ⋯ ⊗ A_n` has the lower end
  `U_1 ⊗ ⋯ ⊗ U_n` and the upper end `⋁_{i_1 + ⋯ + i_n ≤ 1} F_{i_1}(A_1) ⊗ ⋯ ⊗ F_{i_n}(A_n)`,
  where `F_0(A_k) = U_k` and `F_1(A_k) = U'_k` (`Bracketing.tensor_points`,
  `Bracketing.testPolar_tensor_tests`); the empty tensor is `1` and `pol(q)`
  (`Bracketing.points_unit`, `Bracketing.testPolar_unit_tests`); the term with every `i_k = 0`
  lies below the others (`Bracketing.term_zero_subset`), and for `n ≥ 1` the upper end is the
  join of the `n` tensors with one factor at its upper end
  (`Bracketing.testPolar_tensor_tests_eq_one`); the formulas for every bracketing in one statement,
  `Bracketing.ends`.
* **(1)**, the tensor half of its last sentence: `low` is strict monoidal for the tensor, with
  identities as comparison maps (`lowMonoidal`, `low_μ_hom_hom`, `low_ε_hom_hom`), and `up` is
  oplax monoidal for it, with identities (`upOplaxMonoidal`, `up_δ_hom_hom`, `up_η_hom_hom`).
  The rest of (1) is in `Types/Tensor.lean` and `Types/Par.lean`. The par half of the last
  sentence, that `low` is lax and `up` strict monoidal for the par, needs a monoidal structure
  for the par on interval and tight types, which Lean does not define.

A bracketing is a tree whose leaves are interval types or the unit (`Bracketing`), and its
tensor is taken in the monoidal category of interval types (`Bracketing.tensor`, Theorem
4.11(3)); the paper's bracketings of `A_1, …, A_n` are the trees with no unit leaf for `n ≥ 1`,
and the unit alone for `n = 0`, and the statements hold for every tree. The positions of the
factors are `Bracketing.Leaf`; a choice of ends is a function `i` from them to `Fin 2`,
`Bracketing.upCount i` is `i_1 + ⋯ + i_n`, and `Bracketing.term i` is
`F_{i_1}(A_1) ⊗ ⋯ ⊗ F_{i_n}(A_n)`, bracketed as the tree, with `pol(q)` at a unit leaf.

The proof of (2) is the paper's: induction on the bracketing, with the upper end
`(U ⊗ V') ∨ (U' ⊗ V)` of a binary tensor (Theorem 4.11(1),
`SlackType.testPolar_intervalTensor_tests`) and the tensor preserving joins in each argument
(`Focus.closure_pointSums_closure_left`, `Focus.closure_pointSums_closure_right`). In (1), the
comparison maps are maps by `SlackType.low_intervalTensor`, `SlackType.isTight_intervalUnit` and
`SlackType.testPolar_intervalTensor_tests_subset`, and the coherence equations hold in `C`
(`Strict`).

It uses the interval monoidal structure of `TranscendentalSyntaxMathlib.Types.IntervalMonoidal`,
the ends of `TranscendentalSyntaxMathlib.Types.Intervals`, the interval tensor of
`TranscendentalSyntaxMathlib.Types.Tensor`, the slack, interval and tight types and their maps of
`TranscendentalSyntaxMathlib.Types.Types`, the closures and polars of
`TranscendentalSyntaxMathlib.Types.Polars` and the `Strict` coherence lemmas of
`TranscendentalSyntaxMathlib.Types.Monoidal`, and no declaration of the core.
-/

universe v u

namespace Contraction.Logic

open CategoryTheory MonoidalCategory Set

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace SlackType

variable {K : C} {q : Focus (𝟙_ C) K}

/-- **Theorem 4.11(1)**, the upper end: for interval types `A = ⟨U, U'⟩` and `B = ⟨V, V'⟩`,
the allowed points of `A ⊗ B` are `cl((U ⊗s V') ∪ (U' ⊗s V))`, the join
`(U ⊗ V') ∨ (U' ⊗ V)`. It restates the upper end in `SlackType.intervalTensor_eq_ival` as an
equation of predicates, the form that the induction of Proposition 4.13(2) uses. -/
theorem testPolar_intervalTensor_tests {A B : SlackType q} (hA : IsInterval q A)
    (hB : IsInterval q B) :
    q.testPolar (intervalTensor A B).tests =
      q.closure (pointSums A.points (q.testPolar B.tests) ∪
        pointSums (q.testPolar A.tests) B.points) := by
  change q.testPolar (tensorTests A B) = _
  rw [tensorTests_eq hA.2 hB.2, ← Focus.polar_union, ← Focus.closure_eq_testPolar]

/-- The identity is a map from a slack type to an equal one, read along the equality of
interfaces. -/
theorem isMap_id_of_eq {A B : SlackType q} (h : A = B) :
    IsMap A B (eqToHom (congrArg SlackType.interface h)) := by
  subst h
  exact isMap_id A

/-- The identity of `R` is a map `(R, U, X) ⟶ (R, V, Y)` when the points grow, `U ⊆ V`, and the
tests shrink, `Y ⊆ X`. -/
theorem isMap_mk_id {R : C} {U V : Set (𝟙_ C ⟶ R)} {X Y : Set (R ⟶ K)}
    (hc : U ⊆ q.testPolar X) (hc' : V ⊆ q.testPolar Y) (hUV : U ⊆ V) (hYX : Y ⊆ X) :
    IsMap ⟨R, U, X, hc⟩ ⟨R, V, Y, hc'⟩ (𝟙 R) :=
  ⟨fun u hu => by simpa using hUV hu, fun t ht => by simpa using hYX ht⟩

end SlackType

namespace Strict

variable {D : Type*} [Category D] [MonoidalCategory D]

/-- The oplax associativity of `Functor.OplaxMonoidal` with identities as comparison maps. -/
theorem oplax_associativity {X₁ X₂ X₃ : D} (a : (X₁ ⊗ X₂) ⊗ X₃ ⟶ X₁ ⊗ (X₂ ⊗ X₃)) :
    𝟙 _ ≫ 𝟙 (X₁ ⊗ X₂) ▷ X₃ ≫ a = a ≫ 𝟙 _ ≫ X₁ ◁ 𝟙 (X₂ ⊗ X₃) := by
  simp

/-- The oplax left unitality of `Functor.OplaxMonoidal` with identities as comparison maps. -/
theorem oplax_left_unitality {X₁ : D} (a : X₁ ⟶ 𝟙_ D ⊗ X₁) :
    a = a ≫ 𝟙 _ ≫ 𝟙 (𝟙_ D) ▷ X₁ := by
  simp

/-- The oplax right unitality of `Functor.OplaxMonoidal` with identities as comparison maps. -/
theorem oplax_right_unitality {X₁ : D} (a : X₁ ⟶ X₁ ⊗ 𝟙_ D) :
    a = a ≫ 𝟙 _ ≫ X₁ ◁ 𝟙 (𝟙_ D) := by
  simp

end Strict

open SlackType

namespace IntervalType

variable {K : C} {q : Focus (𝟙_ C) K}

/-! ## Proposition 4.13(2): the ends of a bracketed tensor -/

variable (q) in
/-- A *bracketing* of interval types (Proposition 4.13(2)): a tree whose leaves are interval
types or the unit `1`. -/
inductive Bracketing : Type (max u v)
  /-- The unit, the empty tensor. -/
  | unit : Bracketing
  /-- One factor. -/
  | leaf (A : IntervalType q) : Bracketing
  /-- The tensor of two bracketings. -/
  | node (b c : Bracketing) : Bracketing

namespace Bracketing

/-- The tensor `A_1 ⊗ ⋯ ⊗ A_n` of a bracketing, in the monoidal category of interval types
(Theorem 4.11(3)). -/
def tensor : Bracketing q → IntervalType q
  | unit => 𝟙_ (IntervalType q)
  | leaf A => A
  | node b c => tensor b ⊗ tensor c

/-- The positions of the factors of a bracketing. -/
def Leaf : Bracketing q → Type
  | unit => PEmpty
  | leaf _ => PUnit
  | node b c => Leaf b ⊕ Leaf c

/-- For a choice `i` of ends, `0` for the lower and `1` for the upper end of each factor, the
number `i_1 + ⋯ + i_n` of factors taken at their upper end. -/
def upCount : (b : Bracketing q) → (b.Leaf → Fin 2) → ℕ
  | unit, _ => 0
  | leaf _, i => (i PUnit.unit : ℕ)
  | node b c, i => upCount b (i ∘ Sum.inl) + upCount c (i ∘ Sum.inr)

/-- For a choice `i` of ends, the term `F_{i_1}(A_1) ⊗ ⋯ ⊗ F_{i_n}(A_n)`, bracketed as `b`, where
`F_0(A_k) = U_k` and `F_1(A_k) = U'_k = pol(X_k)`, and the empty tensor is `pol(q)`. -/
def term : (b : Bracketing q) → (b.Leaf → Fin 2) → Set (𝟙_ C ⟶ b.tensor.obj.interface)
  | unit, _ => q.testPolar q.accepted
  | leaf A, i => if i PUnit.unit = 0 then A.obj.points else q.testPolar A.obj.tests
  | node b c, i => q.tensor (term b (i ∘ Sum.inl)) (term c (i ∘ Sum.inr))

/-- No factor is taken at its upper end exactly when every factor is taken at its lower end. -/
theorem upCount_eq_zero_iff : (b : Bracketing q) → {i : b.Leaf → Fin 2} →
    b.upCount i = 0 ↔ i = 0
  | unit, _ => ⟨fun _ => funext fun l => PEmpty.elim l, fun _ => rfl⟩
  | leaf _, i => by
      refine ⟨fun h => funext fun l => ?_, fun h => ?_⟩
      · cases l
        exact Fin.val_eq_zero_iff.1 h
      · subst h
        rfl
  | node b c, i => by
      change b.upCount (i ∘ Sum.inl) + c.upCount (i ∘ Sum.inr) = 0 ↔ i = 0
      rw [Nat.add_eq_zero_iff, upCount_eq_zero_iff b, upCount_eq_zero_iff c]
      refine ⟨fun ⟨h1, h2⟩ => funext fun l => ?_, fun h => ⟨?_, ?_⟩⟩
      · cases l with
        | inl l => exact congrFun h1 l
        | inr l => exact congrFun h2 l
      · subst h
        rfl
      · subst h
        rfl

/-- The lower ends of all factors take no factor at its upper end. -/
theorem upCount_zero (b : Bracketing q) : b.upCount 0 = 0 :=
  (upCount_eq_zero_iff b).2 rfl

/-- **Proposition 4.13(2)**, the lower end: `A_1 ⊗ ⋯ ⊗ A_n` has the points `U_1 ⊗ ⋯ ⊗ U_n`, the
term with every `i_k = 0`. -/
theorem tensor_points : (b : Bracketing q) → b.tensor.obj.points = b.term 0
  | unit => rfl
  | leaf A => by
      change A.obj.points = if (0 : Fin 2) = 0 then A.obj.points else q.testPolar A.obj.tests
      rw [ite_eq_left rfl]
  | node b c => by
      change q.tensor b.tensor.obj.points c.tensor.obj.points = q.tensor (b.term 0) (c.term 0)
      rw [tensor_points b, tensor_points c]

/-- **Proposition 4.13(2)**, the upper end: the allowed points of `A_1 ⊗ ⋯ ⊗ A_n` are the join
`⋁_{i_1 + ⋯ + i_n ≤ 1} F_{i_1}(A_1) ⊗ ⋯ ⊗ F_{i_n}(A_n)`, for every bracketing; by induction on
the bracketing, with the upper end of a binary tensor (Theorem 4.11(1)) and the tensor preserving
joins in each argument. -/
theorem testPolar_tensor_tests : (b : Bracketing q) →
    q.testPolar b.tensor.obj.tests = q.closure (⋃ (i) (_ : b.upCount i ≤ 1), b.term i)
  | unit => by
      refine subset_antisymm
        (fun u hu => q.subset_closure _ (mem_iUnion₂.2 ⟨0, Nat.zero_le 1, hu⟩)) ?_
      rw [q.closure_subset_iff (q.isClosed_testPolar _)]
      exact iUnion₂_subset fun _ _ => subset_rfl
  | leaf A => by
      refine subset_antisymm
        (fun u hu => q.subset_closure _ (mem_iUnion₂.2 ⟨fun _ => 1, Fin.is_le _, ?_⟩)) ?_
      · change u ∈ (if (1 : Fin 2) = 0 then A.obj.points else q.testPolar A.obj.tests)
        rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
        exact hu
      · rw [q.closure_subset_iff (q.isClosed_testPolar _)]
        refine iUnion₂_subset fun i _ => ?_
        change (if i PUnit.unit = 0 then A.obj.points else q.testPolar A.obj.tests) ⊆ _
        split_ifs
        · exact A.obj.compatible
        · exact subset_rfl
  | node b c => by
      have hb := testPolar_tensor_tests b
      have hc := testPolar_tensor_tests c
      have hb1 : ∀ i, b.upCount i ≤ 1 → b.term i ⊆ q.testPolar b.tensor.obj.tests :=
        fun i hi => by
          rw [hb]
          exact (subset_iUnion₂ (s := fun i (_ : b.upCount i ≤ 1) => b.term i) i hi).trans
            (q.subset_closure _)
      have hc1 : ∀ j, c.upCount j ≤ 1 → c.term j ⊆ q.testPolar c.tensor.obj.tests :=
        fun j hj => by
          rw [hc]
          exact (subset_iUnion₂ (s := fun j (_ : c.upCount j ≤ 1) => c.term j) j hj).trans
            (q.subset_closure _)
      have hb0 : ∀ i, b.upCount i = 0 → b.term i ⊆ b.tensor.obj.points := fun i hi => by
        rw [(upCount_eq_zero_iff b).1 hi, tensor_points b]
      have hc0 : ∀ j, c.upCount j = 0 → c.term j ⊆ c.tensor.obj.points := fun j hj => by
        rw [(upCount_eq_zero_iff c).1 hj, tensor_points c]
      change q.testPolar (intervalTensor b.tensor.obj c.tensor.obj).tests = _
      rw [testPolar_intervalTensor_tests b.tensor.property c.tensor.property]
      refine subset_antisymm ?_ ?_
      · refine (q.closure_subset_iff (q.isClosed_closure _)).2 (union_subset ?_ ?_)
        · have e : q.closure (pointSums b.tensor.obj.points (q.testPolar c.tensor.obj.tests)) =
              q.closure (pointSums (b.term 0) (⋃ (j) (_ : c.upCount j ≤ 1), c.term j)) := by
            rw [hc, q.closure_pointSums_closure_right, tensor_points b]
          refine (q.subset_closure _).trans (e.subset.trans
            ((q.closure_subset_iff (q.isClosed_closure _)).2 ?_))
          rintro _ ⟨u, hu, v, hv, rfl⟩
          obtain ⟨j, hj, hv⟩ := mem_iUnion₂.1 hv
          refine q.subset_closure _ (mem_iUnion₂.2 ⟨Sum.elim 0 j, ?_, ?_⟩)
          · change b.upCount (Sum.elim 0 j ∘ Sum.inl) + c.upCount (Sum.elim 0 j ∘ Sum.inr) ≤ 1
            rw [Sum.elim_comp_inl, Sum.elim_comp_inr, upCount_zero, zero_add]
            exact hj
          · change sumOfPoints u v ∈
              q.tensor (b.term (Sum.elim 0 j ∘ Sum.inl)) (c.term (Sum.elim 0 j ∘ Sum.inr))
            rw [Sum.elim_comp_inl, Sum.elim_comp_inr]
            exact q.subset_closure _ (sumOfPoints_mem_pointSums hu hv)
        · have e : q.closure (pointSums (q.testPolar b.tensor.obj.tests) c.tensor.obj.points) =
              q.closure (pointSums (⋃ (i) (_ : b.upCount i ≤ 1), b.term i) (c.term 0)) := by
            rw [hb, q.closure_pointSums_closure_left, tensor_points c]
          refine (q.subset_closure _).trans (e.subset.trans
            ((q.closure_subset_iff (q.isClosed_closure _)).2 ?_))
          rintro _ ⟨u, hu, v, hv, rfl⟩
          obtain ⟨i, hi, hu⟩ := mem_iUnion₂.1 hu
          refine q.subset_closure _ (mem_iUnion₂.2 ⟨Sum.elim i 0, ?_, ?_⟩)
          · change b.upCount (Sum.elim i 0 ∘ Sum.inl) + c.upCount (Sum.elim i 0 ∘ Sum.inr) ≤ 1
            rw [Sum.elim_comp_inl, Sum.elim_comp_inr, upCount_zero, add_zero]
            exact hi
          · change sumOfPoints u v ∈
              q.tensor (b.term (Sum.elim i 0 ∘ Sum.inl)) (c.term (Sum.elim i 0 ∘ Sum.inr))
            rw [Sum.elim_comp_inl, Sum.elim_comp_inr]
            exact q.subset_closure _ (sumOfPoints_mem_pointSums hu hv)
      · refine (q.closure_subset_iff (q.isClosed_closure _)).2 (iUnion₂_subset fun i hi => ?_)
        change b.upCount (i ∘ Sum.inl) + c.upCount (i ∘ Sum.inr) ≤ 1 at hi
        change q.closure (pointSums (b.term (i ∘ Sum.inl)) (c.term (i ∘ Sum.inr))) ⊆ _
        refine q.closure_mono ?_
        rcases Nat.eq_zero_or_pos (b.upCount (i ∘ Sum.inl)) with h0 | h0
        · exact (pointSums_mono (hb0 _ h0) (hc1 _ (by omega))).trans subset_union_left
        · exact (pointSums_mono (hb1 _ (by omega)) (hc0 _ (by omega))).trans subset_union_right

/-- **Proposition 4.13(2)**: the term with every `i_k = 0` lies below the others. -/
theorem term_zero_subset : (b : Bracketing q) → (i : b.Leaf → Fin 2) → b.term 0 ⊆ b.term i
  | unit, _ => subset_rfl
  | leaf A, i => by
      change (if (0 : Fin 2) = 0 then A.obj.points else q.testPolar A.obj.tests) ⊆
        (if i PUnit.unit = 0 then A.obj.points else q.testPolar A.obj.tests)
      rw [ite_eq_left rfl]
      split_ifs
      · exact subset_rfl
      · exact A.obj.compatible
  | node b c, i =>
      q.tensor_mono (term_zero_subset b (i ∘ Sum.inl)) (term_zero_subset c (i ∘ Sum.inr))

/-- A bracketing with a factor has a choice of ends with one factor at its upper end. -/
theorem exists_upCount_eq_one : (b : Bracketing q) → Nonempty b.Leaf → ∃ i, b.upCount i = 1
  | unit, ⟨l⟩ => PEmpty.elim l
  | leaf _, _ => ⟨fun _ => 1, rfl⟩
  | node b c, ⟨l⟩ => by
      cases l with
      | inl l =>
        obtain ⟨i, hi⟩ := exists_upCount_eq_one b ⟨l⟩
        refine ⟨Sum.elim i 0, ?_⟩
        change b.upCount (Sum.elim i 0 ∘ Sum.inl) + c.upCount (Sum.elim i 0 ∘ Sum.inr) = 1
        rw [Sum.elim_comp_inl, Sum.elim_comp_inr, upCount_zero, hi]
      | inr l =>
        obtain ⟨j, hj⟩ := exists_upCount_eq_one c ⟨l⟩
        refine ⟨Sum.elim 0 j, ?_⟩
        change b.upCount (Sum.elim 0 j ∘ Sum.inl) + c.upCount (Sum.elim 0 j ∘ Sum.inr) = 1
        rw [Sum.elim_comp_inl, Sum.elim_comp_inr, upCount_zero, hj]

/-- **Proposition 4.13(2)**: for `n ≥ 1`, the upper end of `A_1 ⊗ ⋯ ⊗ A_n` is the join of the
`n` tensors with one factor at its upper end. -/
theorem testPolar_tensor_tests_eq_one (b : Bracketing q) (hb : Nonempty b.Leaf) :
    q.testPolar b.tensor.obj.tests = q.closure (⋃ (i) (_ : b.upCount i = 1), b.term i) := by
  rw [testPolar_tensor_tests]
  obtain ⟨i₁, hi₁⟩ := exists_upCount_eq_one b hb
  refine subset_antisymm ?_ (q.closure_mono (iUnion₂_mono' fun i hi => ⟨i, hi.le, subset_rfl⟩))
  rw [q.closure_subset_iff (q.isClosed_closure _)]
  refine iUnion₂_subset fun i hi => ?_
  rcases Nat.lt_or_ge (b.upCount i) 1 with h | h
  · rw [(upCount_eq_zero_iff b).1 (show b.upCount i = 0 by omega)]
    exact (term_zero_subset b i₁).trans
      ((subset_iUnion₂ (s := fun i (_ : b.upCount i = 1) => b.term i) i₁ hi₁).trans
        (q.subset_closure _))
  · exact (subset_iUnion₂ (s := fun i (_ : b.upCount i = 1) => b.term i) i (by omega)).trans
      (q.subset_closure _)

/-- **Proposition 4.13(2)**, `n = 0`: the empty tensor is `1`, with the points `pol(q)`. -/
theorem points_unit : (unit : Bracketing q).tensor.obj.points = q.testPolar q.accepted := rfl

/-- **Proposition 4.13(2)**, `n = 0`: the upper end of the empty tensor is `pol(q)`. -/
theorem testPolar_unit_tests :
    q.testPolar (unit : Bracketing q).tensor.obj.tests = q.testPolar q.accepted := rfl

/-- **Proposition 4.13(2)** (Paper III at main 2edd31c7, LOG-040), in one statement: for every
bracketing, the lower end `U_1 ⊗ ⋯ ⊗ U_n`, the upper end
`⋁_{i_1 + ⋯ + i_n ≤ 1} F_{i_1}(A_1) ⊗ ⋯ ⊗ F_{i_n}(A_n)`, the term with every `i_k = 0` below the
others, and, with a factor, the upper end as the join of the tensors with one factor at its upper
end. -/
theorem ends (b : Bracketing q) :
    b.tensor.obj.points = b.term 0 ∧
      q.testPolar b.tensor.obj.tests = q.closure (⋃ (i) (_ : b.upCount i ≤ 1), b.term i) ∧
      (∀ i, b.term 0 ⊆ b.term i) ∧
      (Nonempty b.Leaf →
        q.testPolar b.tensor.obj.tests = q.closure (⋃ (i) (_ : b.upCount i = 1), b.term i)) :=
  ⟨tensor_points b, testPolar_tensor_tests b, term_zero_subset b,
    testPolar_tensor_tests_eq_one b⟩

end Bracketing

/-! ## Proposition 4.13(1): `low` is strict and `up` oplax monoidal for the tensor -/

variable (q) in
/-- The comparison `low A ⊗ low B ≅ low(A ⊗ B)`, the identity both ways, by
`low(A ⊗ B) = low A ⊗ low B` (`SlackType.low_intervalTensor`). -/
def lowμIso (A B : IntervalType q) : (low q).obj A ⊗ (low q).obj B ≅ (low q).obj (A ⊗ B) :=
  (IsTight q).isoMk
    { hom := Hom.mk' (𝟙 _) (isMap_id_of_eq (low_intervalTensor A.property B.property).symm)
      inv := Hom.mk' (𝟙 _) (isMap_id_of_eq (low_intervalTensor A.property B.property))
      hom_inv_id := by ext; exact Category.id_comp _
      inv_hom_id := by ext; exact Category.id_comp _ }

variable (q) in
/-- The comparison `1 ≅ low 1`, the identity both ways, as the unit is tight
(`SlackType.isTight_intervalUnit`). -/
def lowεIso : 𝟙_ (TightType q) ≅ (low q).obj (𝟙_ (IntervalType q)) :=
  (IsTight q).isoMk
    { hom := Hom.mk' (𝟙 _) (isMap_id_of_eq (isTight_intervalUnit (q := q)).ival_eq.symm)
      inv := Hom.mk' (𝟙 _) (isMap_id_of_eq (isTight_intervalUnit (q := q)).ival_eq)
      hom_inv_id := by ext; exact Category.id_comp _
      inv_hom_id := by ext; exact Category.id_comp _ }

variable (q) in
/-- `low` carries the monoidal structure with identities as comparison maps. -/
def lowCoreMonoidal : (low q).CoreMonoidal where
  εIso := lowεIso q
  μIso := lowμIso q
  μIso_hom_natural_left _ _ := by ext; exact Strict.natural _
  μIso_hom_natural_right _ _ := by ext; exact Strict.natural _
  associativity _ _ _ := by ext; exact Strict.associativity _
  left_unitality _ := by ext; exact Strict.left_unitality _
  right_unitality _ := by ext; exact Strict.right_unitality _

/-- **Proposition 4.13(1)** (Paper III at main 2edd31c7, LOG-040): `low` is strict monoidal for
the tensor, with identities as comparison maps (`low_μ_hom_hom`, `low_ε_hom_hom`). -/
instance lowMonoidal : (low q).Monoidal :=
  (lowCoreMonoidal q).toMonoidal

/-- The comparison `low A ⊗ low B ⟶ low(A ⊗ B)` is the identity. -/
@[simp] theorem low_μ_hom_hom (A B : IntervalType q) :
    (Functor.LaxMonoidal.μ (low q) A B).hom.hom = 𝟙 _ := rfl

/-- The comparison `1 ⟶ low 1` is the identity. -/
@[simp] theorem low_ε_hom_hom : (Functor.LaxMonoidal.ε (low q)).hom.hom = 𝟙 _ := rfl

/-- The comparison `low(A ⊗ B) ⟶ low A ⊗ low B` is the identity. -/
@[simp] theorem low_δ_hom_hom (A B : IntervalType q) :
    (Functor.OplaxMonoidal.δ (low q) A B).hom.hom = 𝟙 _ := rfl

/-- The comparison `low 1 ⟶ 1` is the identity. -/
@[simp] theorem low_η_hom_hom : (Functor.OplaxMonoidal.η (low q)).hom.hom = 𝟙 _ := rfl

variable (q) in
/-- **Proposition 4.13(1)**: the identity is a map `up(A ⊗ B) ⟶ up A ⊗ up B` of tight types, as
the upper end of `A ⊗ B` lies below `U' ⊗ V'` (`SlackType.testPolar_intervalTensor_tests_subset`).
It restates `SlackType.isMap_up_intervalTensor` for the objects of `up q`, as the instance
`upOplaxMonoidal` needs it. -/
theorem isMap_up_obj_tensor (A B : IntervalType q) :
    IsMap ((up q).obj (A ⊗ B)).obj ((up q).obj A ⊗ (up q).obj B).obj (𝟙 _) := by
  have hU : ((up q).obj (A ⊗ B)).obj.points ⊆ ((up q).obj A ⊗ (up q).obj B).obj.points :=
    testPolar_intervalTensor_tests_subset A.property B.property
  exact isMap_mk_id _ _ hU (((up q).obj A ⊗ (up q).obj B).property.2.subset.trans
    ((q.polar_anti hU).trans ((up q).obj (A ⊗ B)).property.2.symm.subset))

/-- **Proposition 4.13(1)** (Paper III at main 2edd31c7, LOG-040): `up` is oplax monoidal for the
tensor, with identities as comparison maps (`up_δ_hom_hom`, `up_η_hom_hom`); `up 1` is `1`. -/
instance upOplaxMonoidal : (up q).OplaxMonoidal where
  η := ObjectProperty.homMk (Hom.mk' (𝟙 _) (isMap_id _))
  δ A B := ObjectProperty.homMk (Hom.mk' (𝟙 _) (isMap_up_obj_tensor q A B))
  δ_natural_left _ _ := by ext; exact (Strict.natural _).symm
  δ_natural_right _ _ := by ext; exact (Strict.natural _).symm
  oplax_associativity _ _ _ := by ext; exact Strict.oplax_associativity _
  oplax_left_unitality _ := by ext; exact Strict.oplax_left_unitality _
  oplax_right_unitality _ := by ext; exact Strict.oplax_right_unitality _

/-- The comparison `up(A ⊗ B) ⟶ up A ⊗ up B` is the identity. -/
@[simp] theorem up_δ_hom_hom (A B : IntervalType q) :
    (Functor.OplaxMonoidal.δ (up q) A B).hom.hom = 𝟙 _ := rfl

/-- The comparison `up 1 ⟶ 1` is the identity. -/
@[simp] theorem up_η_hom_hom : (Functor.OplaxMonoidal.η (up q)).hom.hom = 𝟙 _ := rfl

end IntervalType

end Contraction.Logic
