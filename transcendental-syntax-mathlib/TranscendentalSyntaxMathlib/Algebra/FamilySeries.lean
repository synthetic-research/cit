import Mathlib.CategoryTheory.EqToHom
import Mathlib.GroupTheory.Perm.DomMulAct
import TranscendentalSyntaxMathlib.Algebra.ClassSeries
import TranscendentalSyntaxMathlib.Algebra.GroupoidSeries

/-!
# The groupoid of families and the series of copies

Paper II (Algebra) at main c21fa109, Lemma 4.8(1) (ALG-032), *Copies*, for groupoids with weights,
degrees and values: `Fam(X)` is finite in each degree and `μ(Fam(X)) = e^{μ(X)}`, with the count
of the automorphisms of a family that followed Lemma 4.6 at main 1bc4e5e9, where c21fa109 uses the
fibres over finite sets. The groupoid of families is that of Paper I (Structure) at main 1bc4e5e9,
Definition 4.10(2) (STR-053), with the families indexed by `Fin m` instead of finite sets.

* `FiniteFamily Y`: a family `(x_0, …, x_{m-1})` of objects; a morphism `(φ, g)` is a bijection
  `φ` of the indices with morphisms `g_i : x_i → x'_{φ i}`; `FiniteFamily.groupoid`.
* `FiniteFamily.classes`: the multiset of the classes of the members. Two families are isomorphic
  exactly when they have the same classes (`FiniteFamily.isoClass_eq_iff_classes_eq`), and every
  multiset of classes is that of a family (`FiniteFamily.classes_ofClasses`): the classes of
  families are the multiplicities `IsoClasses Y →₀ ℕ`.
* `FiniteFamily.natCard_hom_self`: a family with `m_κ` members in each class `κ` has
  `∏_κ m_κ! · ∏_i |Aut x_i|` automorphisms, the order of `∏_κ Aut(x_κ) ≀ 𝔖_{m_κ}`; the bijections
  of the indices that keep classes are counted by Mathlib's `DomMulAct.stabilizer_card'`.
* `ValuedGroupoid.families`: `Fam(X)`, with weights multiplied, degrees added and values
  multiplied. `families_term`: the term of a family is `∏_κ c_κ^{m_κ}/m_κ!`, with `c_κ` the term
  of the class `κ`.
* `FiniteInEachDegree.families` and `seriesExp_series` (Lemma 4.8(1)): if `X` has degrees at
  least `1` and is finite in each degree, then `Fam(X)` is finite in each degree; if moreover `X`
  has finite hom-sets and the field has characteristic `0`, then `e^{μ(X)} = μ(Fam(X))`. The
  finiteness of `Fam(X)` needs that of `X`: a discrete groupoid with infinitely many objects of
  degree `1` has infinitely many classes of one-member families of degree `1`. The classes of
  `Fam(X)` of degree `d` correspond to the multiplicities of total degree `d`
  (`bijOn_classMultiplicities`), and `seriesExp_classSeries` sums them into the exponential.

The package declarations used are `IsoClasses`, `isoClass`, `isoClass_eq_iff`, `isoClass_out`,
`nonempty_hom_out`, `natCard_hom_self_eq`, `natCard_hom_of_hom`, and `ValuedGroupoid` with
`term`, `series`, `coeff_series` and `FiniteInEachDegree`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`), `classSeries`, `mem_classesUpTo`,
`familiesOfDegree`, `mem_familiesOfDegree`, `familySeries` and `seriesExp_classSeries`
(`TranscendentalSyntaxMathlib/Algebra/ClassSeries.lean`), and `seriesExp`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v

/-! ## The groupoid of families -/

/-- A finite family of objects of `Y`, indexed by `Fin size`. -/
structure FiniteFamily (Y : Type u) where
  /-- The number of members. -/
  size : ℕ
  /-- The members. -/
  member : Fin size → Y

namespace FiniteFamily

variable {Y : Type u} [Groupoid.{v} Y]

/-- A morphism of families: a bijection of the indices and a morphism of `Y` at each member. -/
structure Hom (F F' : FiniteFamily Y) where
  /-- The bijection of the indices. -/
  perm : Fin F.size ≃ Fin F'.size
  /-- The morphism at each member. -/
  map (i : Fin F.size) : F.member i ⟶ F'.member (perm i)

namespace Hom

variable {F F' F'' : FiniteFamily Y}

theorem ext' {f g : Hom F F'} (hp : f.perm = g.perm)
    (hm : ∀ i, f.map i = g.map i ≫ eqToHom (by rw [hp])) : f = g := by
  obtain ⟨p, m⟩ := f
  obtain ⟨q, n⟩ := g
  cases hp
  simp only [eqToHom_refl, Category.comp_id] at hm
  congr
  funext i
  exact hm i

/-- Moving a morphism of a family along an equality of indices. -/
theorem map_eqToHom (f : Hom F F') {i i' : Fin F.size} (h : i = i') :
    f.map i ≫ eqToHom (by rw [h]) = eqToHom (by rw [h]) ≫ f.map i' := by
  subst h
  simp

/-- A morphism of a family followed by the inverse of its morphism at an equal index. -/
theorem map_comp_inv (f : Hom F F') {i i' : Fin F.size} (h : i = i') :
    f.map i ≫ eqToHom (by rw [h]) ≫ CategoryTheory.inv (f.map i') = eqToHom (by rw [h]) := by
  subst h
  simp

/-- The identity of a family. -/
def id (F : FiniteFamily Y) : Hom F F := ⟨Equiv.refl _, fun _ => 𝟙 _⟩

/-- The composite of two morphisms of families. -/
def comp (f : Hom F F') (g : Hom F' F'') : Hom F F'' :=
  ⟨f.perm.trans g.perm, fun i => f.map i ≫ g.map (f.perm i)⟩

/-- The inverse of a morphism of families. -/
noncomputable def inv (f : Hom F F') : Hom F' F :=
  ⟨f.perm.symm, fun j => eqToHom (congrArg F'.member (f.perm.apply_symm_apply j).symm) ≫
    CategoryTheory.inv (f.map (f.perm.symm j))⟩

end Hom

/-- **The groupoid of families** `Fam(Y)` (Paper I, Definition 4.10(2)), with the families indexed
by `Fin m`. -/
noncomputable instance groupoid : Groupoid (FiniteFamily Y) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext' rfl fun i => by simp [Hom.comp, Hom.id]
  comp_id f := Hom.ext' rfl fun i => by simp [Hom.comp, Hom.id]
  assoc f g h := Hom.ext' rfl fun i => by simp [Hom.comp]
  inv := Hom.inv
  inv_comp f := Hom.ext' (Equiv.symm_trans_self _) fun j => by
    simp [Hom.comp, Hom.inv, Hom.id]
  comp_inv f := Hom.ext' (Equiv.self_trans_symm _) fun i => by
    simp only [Hom.comp, Hom.inv, Hom.id]
    exact (Hom.map_comp_inv f (f.perm.symm_apply_apply i).symm).trans (Category.id_comp _).symm

/-! ## The classes of a family -/

/-- The classes of the members of a family, with their multiplicities. -/
noncomputable def classes (F : FiniteFamily Y) : Multiset (IsoClasses Y) :=
  Finset.univ.val.map fun i => isoClass (F.member i)

open Classical in
/-- The number of members in a class is the number of indices in its fibre. -/
theorem count_classes (F : FiniteFamily Y) (κ : IsoClasses Y) :
    (classes F).count κ = Fintype.card {i // isoClass (F.member i) = κ} := by
  rw [classes, Multiset.count_map, Fintype.card_subtype]
  simp only [eq_comm (a := κ)]
  rfl

/-- Isomorphic families have the same classes. -/
theorem classes_eq_of_hom {F F' : FiniteFamily Y} (f : F ⟶ F') : classes F = classes F' := by
  have h : ∀ i, isoClass (F.member i) = isoClass (F'.member (f.perm i)) := fun i =>
    isoClass_eq_iff.2 ⟨f.map i⟩
  have hcomp : (fun i => isoClass (F'.member (f.perm i))) =
      (fun j => isoClass (F'.member j)) ∘ f.perm := rfl
  rw [classes, Multiset.map_congr rfl fun i _ => h i, hcomp, ← Multiset.map_map,
    Multiset.map_univ_val_equiv]
  rfl

/-- Families with the same classes are isomorphic. -/
theorem nonempty_hom_of_classes_eq {F F' : FiniteFamily Y} (h : classes F = classes F') :
    Nonempty (F ⟶ F') := by
  classical
  have hc : ∀ κ, Fintype.card {i // isoClass (F.member i) = κ} =
      Fintype.card {j // isoClass (F'.member j) = κ} := fun κ => by
    rw [← count_classes, ← count_classes, h]
  let e : ∀ κ, {i // isoClass (F.member i) = κ} ≃ {j // isoClass (F'.member j) = κ} :=
    fun κ => Fintype.equivOfCardEq (hc κ)
  let φ := Equiv.ofFiberEquiv e
  have hφ : ∀ i, isoClass (F.member i) = isoClass (F'.member (φ i)) := fun i =>
    (Equiv.ofFiberEquiv_map e i).symm
  exact ⟨⟨φ, fun i => (isoClass_eq_iff.1 (hφ i)).some⟩⟩

theorem isoClass_eq_iff_classes_eq {F F' : FiniteFamily Y} :
    isoClass F = isoClass F' ↔ classes F = classes F' :=
  ⟨fun h => classes_eq_of_hom (isoClass_eq_iff.1 h).some,
    fun h => isoClass_eq_iff.2 (nonempty_hom_of_classes_eq h)⟩

/-- A family with given classes: a member at each class, as many times as it is counted. -/
noncomputable def ofClasses (s : Multiset (IsoClasses Y)) : FiniteFamily Y :=
  ⟨s.toList.length, fun i => (s.toList.get i).out⟩

theorem classes_ofClasses (s : Multiset (IsoClasses Y)) : classes (ofClasses s) = s := by
  rw [classes, ofClasses]
  simp only [isoClass_out]
  rw [Finset.val_univ_fin, Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get,
    Multiset.coe_toList]

/-! ## Products over the members -/

open Classical in
/-- A product over the members of a function constant on classes is a product over the classes. -/
theorem prod_member {N : Type*} [CommMonoid N] (F : FiniteFamily Y) (g : Y → N)
    (hg : ∀ ⦃y y' : Y⦄, (y ⟶ y') → g y' = g y) :
    ∏ i, g (F.member i) = ∏ κ ∈ (classes F).toFinset, g κ.out ^ (classes F).count κ := by
  have h : ∀ i, g (F.member i) = g (isoClass (F.member i)).out := fun i =>
    hg (nonempty_hom_out _).some
  rw [Finset.prod_congr rfl fun i _ => h i,
    Finset.prod_comp (fun κ : IsoClasses Y => g κ.out) fun i => isoClass (F.member i)]
  refine Finset.prod_congr rfl fun κ _ => ?_
  rw [count_classes, Fintype.card_subtype]

open Classical in
/-- A sum over the members of a function constant on classes is a sum over the classes. -/
theorem sum_member {N : Type*} [AddCommMonoid N] (F : FiniteFamily Y) (g : Y → N)
    (hg : ∀ ⦃y y' : Y⦄, (y ⟶ y') → g y' = g y) :
    ∑ i, g (F.member i) = ∑ κ ∈ (classes F).toFinset, (classes F).count κ • g κ.out := by
  have h : ∀ i, g (F.member i) = g (isoClass (F.member i)).out := fun i =>
    hg (nonempty_hom_out _).some
  rw [Finset.sum_congr rfl fun i _ => h i,
    Finset.sum_comp (fun κ : IsoClasses Y => g κ.out) fun i => isoClass (F.member i)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [count_classes, Fintype.card_subtype]

/-! ## Automorphisms -/

/-- A morphism of families is a bijection of the indices with a morphism at each member. -/
def homEquiv (F F' : FiniteFamily Y) :
    (F ⟶ F') ≃ Σ σ : Fin F.size ≃ Fin F'.size, ∀ i, F.member i ⟶ F'.member (σ i) where
  toFun f := ⟨f.perm, f.map⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [∀ y y' : Y, Finite (y ⟶ y')]

instance (F F' : FiniteFamily Y) : Finite (F ⟶ F') :=
  Finite.of_equiv _ (homEquiv F F').symm

open Classical in
/-- **The automorphisms of a family** (after Paper II's Lemma 4.6 at main 1bc4e5e9): a family with
`m_κ` members in each class `κ` has `∏_κ m_κ! |Aut x_κ|^{m_κ}` automorphisms, the order of
`∏_κ Aut(x_κ) ≀ 𝔖_{m_κ}`. Here the second factor is the product over the members. -/
theorem natCard_hom_self (F : FiniteFamily Y) :
    Nat.card (F ⟶ F) = (∏ κ ∈ (classes F).toFinset, ((classes F).count κ).factorial) *
      ∏ i, Nat.card (F.member i ⟶ F.member i) := by
  set f : Fin F.size → IsoClasses Y := fun i => isoClass (F.member i) with hf
  have hσ : ∀ σ : Equiv.Perm (Fin F.size), ∏ i, Nat.card (F.member i ⟶ F.member (σ i)) =
      if f ∘ σ = f then ∏ i, Nat.card (F.member i ⟶ F.member i) else 0 := fun σ => by
    split_ifs with h
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hi : isoClass (F.member i) = isoClass (F.member (σ i)) := (congrFun h i).symm
      exact natCard_hom_of_hom (isoClass_eq_iff.1 hi).some
    · obtain ⟨i, hi⟩ : ∃ i, f (σ i) ≠ f i := by
        by_contra hne
        push Not at hne
        exact h (funext hne)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have : IsEmpty (F.member i ⟶ F.member (σ i)) :=
        not_nonempty_iff.1 fun hne => hi (isoClass_eq_iff.2 hne).symm
      exact Nat.card_of_isEmpty
  rw [Nat.card_congr (homEquiv F F), Nat.card_sigma]
  simp only [Nat.card_pi]
  rw [Finset.sum_congr rfl fun σ _ => hσ σ, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype, DomMulAct.stabilizer_card' f]
  congr 1
  refine Finset.prod_congr rfl fun κ _ => ?_
  rw [count_classes]

end FiniteFamily

/-! ## The valued groupoid of families -/

namespace ValuedGroupoid

variable {k M : Type*} {Y : Type u} [Groupoid.{v} Y]

section Families

variable [CommMonoid k] [CommMonoid M] (X : ValuedGroupoid k M Y)

/-- **The valued groupoid of families** `Fam(X)` (Paper I, Definition 4.10(2)): a family has the
product of the weights, the sum of the degrees and the product of the values of its members. -/
def families : ValuedGroupoid k M (FiniteFamily Y) where
  weight F := ∏ i, X.weight (F.member i)
  degree F := ∑ i, X.degree (F.member i)
  value F := ∏ i, X.value (F.member i)
  weight_eq_of_hom f :=
    (Fintype.prod_equiv f.perm _ _ fun i => (X.weight_eq_of_hom (f.map i)).symm).symm
  degree_eq_of_hom f :=
    (Fintype.sum_equiv f.perm _ _ fun i => (X.degree_eq_of_hom (f.map i)).symm).symm
  value_eq_of_hom f :=
    (Fintype.prod_equiv f.perm _ _ fun i => (X.value_eq_of_hom (f.map i)).symm).symm

theorem families_weight (F : FiniteFamily Y) :
    X.families.weight F = ∏ i, X.weight (F.member i) := rfl

theorem families_degree (F : FiniteFamily Y) :
    X.families.degree F = ∑ i, X.degree (F.member i) := rfl

theorem families_value (F : FiniteFamily Y) : X.families.value F = ∏ i, X.value (F.member i) := rfl

open Classical in
/-- The degree of a family read off its classes: `∑_κ m_κ n(x_κ)`. -/
theorem families_degree_eq (F : FiniteFamily Y) :
    X.families.degree F =
      (Multiset.toFinsupp (FiniteFamily.classes F)).sum fun κ j => j * X.degree κ.out := by
  rw [families_degree, FiniteFamily.sum_member F X.degree fun _ _ f => X.degree_eq_of_hom f,
    Finsupp.sum,
    Multiset.toFinsupp_support]
  rfl

end Families

section Terms

variable [Field k] [CharZero k] [CommMonoid M] (X : ValuedGroupoid k M Y)
  [∀ y y' : Y, Finite (y ⟶ y')]

open Classical in
/-- **The term of a family** read off its classes: with `m_κ` members in each class `κ`, it is
`∏_κ c_κ^{m_κ} / m_κ!`, where `c_κ = w(x_κ)/|Aut x_κ| v(x_κ)` is the term of the class. -/
theorem families_term (F : FiniteFamily Y) :
    X.families.term F = (Multiset.toFinsupp (FiniteFamily.classes F)).prod
      fun κ j => ((j.factorial : ℚ)⁻¹ • X.term κ.out ^ j) := by
  set S := (FiniteFamily.classes F).toFinset
  set c := fun κ => (FiniteFamily.classes F).count κ
  have hw := FiniteFamily.prod_member F X.weight fun _ _ f => X.weight_eq_of_hom f
  have hv := FiniteFamily.prod_member F X.value fun _ _ f => X.value_eq_of_hom f
  have ha := FiniteFamily.prod_member F (fun y => Nat.card (y ⟶ y)) fun _ _ f =>
    (natCard_hom_self_eq f).symm
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  simp only [Multiset.toFinsupp_apply, term, MonoidAlgebra.single_pow, MonoidAlgebra.smul_single]
  rw [MonoidAlgebra.prod_single, families_value, families_weight, hv, hw,
    FiniteFamily.natCard_hom_self, ha]
  congr 1
  push_cast
  rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun κ _ => ?_
  rw [Rat.smul_def]
  push_cast
  ring

end Terms

/-! ## Copies: the series of families is the exponential -/

section Copies

variable (X : ValuedGroupoid k M Y)

/-- Finitely many classes of each degree give finitely many of degree at most `d`. -/
theorem FiniteInEachDegree.le {X : ValuedGroupoid k M Y} (hX : X.FiniteInEachDegree) (d : ℕ) :
    {κ : IsoClasses Y | X.degree κ.out ≤ d}.Finite := by
  have h : {κ : IsoClasses Y | X.degree κ.out ≤ d} =
      ⋃ e ∈ Finset.range (d + 1), {κ : IsoClasses Y | X.degree κ.out = e} := by
    ext κ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    exact ⟨fun h => ⟨_, Nat.lt_succ_of_le h, rfl⟩, fun ⟨e, he, h⟩ => h ▸ Nat.le_of_lt_succ he⟩
  rw [h]
  exact (Finset.range (d + 1)).finite_toSet.biUnion fun e _ => hX e

variable [Field k] [CommMonoid M]

/-- The series of a valued groupoid finite in each degree is the series of its classes
(`classSeries`), each class with its degree and its term. -/
theorem series_eq_classSeries (hX : X.FiniteInEachDegree) :
    X.series =
      classSeries (fun κ : IsoClasses Y => X.degree κ.out) hX.le fun κ => X.term κ.out := by
  refine PowerSeries.ext fun d => ?_
  rw [coeff_series, classSeries, PowerSeries.coeff_mk, finsum_mem_eq_finite_toFinset_sum _ (hX d)]
  refine Finset.sum_congr (Finset.ext fun κ => ?_) fun _ _ => rfl
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, mem_classesUpTo]
  omega

/-- The multiplicities of the classes of a family. -/
noncomputable def classMultiplicities (Φ : IsoClasses (FiniteFamily Y)) : IsoClasses Y →₀ ℕ :=
  open Classical in Multiset.toFinsupp (FiniteFamily.classes Φ.out)

open Classical in
theorem classMultiplicities_injective :
    Function.Injective (classMultiplicities (Y := Y)) := fun Φ Φ' h => by
  rw [← isoClass_out Φ, ← isoClass_out Φ', FiniteFamily.isoClass_eq_iff_classes_eq]
  exact Multiset.toFinsupp.injective h

open Classical in
theorem classMultiplicities_isoClass_ofClasses (m : IsoClasses Y →₀ ℕ) :
    classMultiplicities (isoClass (FiniteFamily.ofClasses (Finsupp.toMultiset m))) = m := by
  rw [classMultiplicities, FiniteFamily.classes_eq_of_hom (nonempty_hom_out _).some,
    FiniteFamily.classes_ofClasses, Finsupp.toMultiset_toFinsupp]

/-- The classes of families of degree `d` correspond to the multiplicities of total degree `d`. -/
theorem bijOn_classMultiplicities (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) (d : ℕ) :
    Set.BijOn classMultiplicities {Φ : IsoClasses (FiniteFamily Y) | X.families.degree Φ.out = d}
      ↑(familiesOfDegree (fun κ : IsoClasses Y => X.degree κ.out) hX.le d) := by
  classical
  have hn' : ∀ κ : IsoClasses Y, 1 ≤ X.degree κ.out := fun κ => hn _
  refine ⟨fun Φ hΦ => ?_, fun Φ _ Φ' _ h => classMultiplicities_injective h, fun m hm => ?_⟩
  · rw [Finset.mem_coe, mem_familiesOfDegree hn', ← hΦ, families_degree_eq]
    rfl
  · rw [Finset.mem_coe, mem_familiesOfDegree hn'] at hm
    refine ⟨isoClass (FiniteFamily.ofClasses (Finsupp.toMultiset m)), ?_,
      classMultiplicities_isoClass_ofClasses m⟩
    rw [Set.mem_ofPred_eq, families_degree_eq, ← hm]
    congr 1
    exact classMultiplicities_isoClass_ofClasses m

/-- **Lemma 4.8(1), finiteness** (abstract form): with degrees at least `1`, if `X` is finite in
each degree, so is `Fam(X)`. -/
theorem FiniteInEachDegree.families (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    X.families.FiniteInEachDegree := fun d =>
  Set.Finite.of_injOn (bijOn_classMultiplicities X hn hX d).mapsTo
    (bijOn_classMultiplicities X hn hX d).injOn (Finset.finite_toSet _)

variable [CharZero k] [∀ y y' : Y, Finite (y ⟶ y')]

/-- The series of the families is the series of the families of classes (`familySeries`). -/
theorem families_series (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    X.families.series =
      familySeries (fun κ : IsoClasses Y => X.degree κ.out) hX.le fun κ => X.term κ.out := by
  classical
  refine PowerSeries.ext fun d => ?_
  rw [coeff_series, familySeries, PowerSeries.coeff_mk, ← finsum_mem_coe_finset]
  refine finsum_mem_eq_of_bijOn classMultiplicities (bijOn_classMultiplicities X hn hX d)
    fun Φ _ => ?_
  rw [families_term, classMultiplicities]

/-- **Lemma 4.8(1)** (Paper II (Algebra) at main c21fa109, ALG-032), *Copies*, for valued
groupoids: for `X` with finite hom-sets and degrees at least `1`, finite in each degree, with
weights in a field of characteristic `0` and values in a commutative monoid, `Fam(X)` is finite
in each degree (`FiniteInEachDegree.families`) and `μ(Fam(X)) = e^{μ(X)}`. -/
theorem seriesExp_series (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    seriesExp X.series = X.families.series := by
  rw [series_eq_classSeries X hX, families_series X hn hX]
  exact seriesExp_classSeries (fun κ => hn _) _

end Copies

end ValuedGroupoid

end Contraction
