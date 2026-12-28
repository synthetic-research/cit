import TranscendentalSyntaxMathlib.Algebra.ContextCounts

/-!
# Counts beside a context, as cardinals

Paper I (Structure) at main c21fa109, Corollary "Factoring"(2) (STR-128) with the counts as
cardinals, as Definition "Observations"(2) reads them ("the number of classes of objects `x` with
`p(x) ∼ K`, a cardinal"), for a locally finite polynomial `F` from a groupoid `I` to a groupoid `J`,
both with finite hom-sets, in place of the execution of a programme: two groupoids `X` and `X'`
over `I` with degrees at least `1`, finitely many classes of each degree and the same character
have extensions `Ext_F(X + Z)` and `Ext_F(X' + Z)` whose classes of degree `n` over `K` are in
bijection, for every groupoid `Z` over `I` with degrees at least `1`, finite in each degree or
not. `TranscendentalSyntaxMathlib/Algebra/ContextCounts.lean` proves the same counts in `ℕ∞`,
which does not tell infinite cardinals apart.

* `nonempty_equiv_of_fibres`: bijections between the fibres of two maps to one type glue into a
  bijection.
* `finite_support_eq`, `natCard_support_subset_eq_sum` and
  `nonempty_equiv_of_natCard_support_subset`: **counting by supports**: two types with maps to
  the finite subsets of a type `ι` are in bijection when, for every finite `T`, they have finitely
  many elements of support in `T`, and as many; the numbers of elements of each support then agree
  by strong induction on `T`.
* `GroupoidOver.classesOverEquiv`: an equivalence over `B` that keeps degrees gives a bijection
  between the classes of degree `n` over `K`.
* `GroupoidPolynomial.meetsSubsetEquiv`: the classes of `Ext_F(X + Z)` whose finite set of met
  classes of `Z` lies in `T`, as a subtype and as a set.
* `GroupoidPolynomial.nonempty_equiv_classesOver_over_sum`: **Corollary "Factoring"(2)**, abstract
  form, the counts as cardinals: a bijection between the classes of degree `n` over `K` of
  `Ext_F(X + Z)` and of `Ext_F(X' + Z)`.

The proof is the paper's. For a finite set `S` of classes of the context, the classes of
`Ext_F(X + Z)` of degree `n` over `K` that meet only classes of `S`, `N_S` of them, are finitely
many, and as many as those of `Ext_F(X' + Z)`, by part (1) for one stage beside `Z|_S`
(`GroupoidPolynomial.meets_subset_congr`). So the numbers `c_S` of the classes that meet exactly
the classes of `S` are the same for `X` and `X'`: strong induction on `S` solves the paper's
identity `N_S = ∑_{S' ⊆ S} c_{S'}` for `c_S`, in place of its inclusion and exclusion formula.
The classes split by the finite set of classes of `Z` that their objects meet, the same for
isomorphic objects (`GroupoidPolynomial.Extension.meets`,
`GroupoidPolynomial.Extension.finite_meets`), and bijections chosen for each `S` glue into a
bijection of the classes, which gives the paper's sum over the finite sets `S` as an equality of
cardinals.

The package declarations used are `IsoClasses`, `ValuedGroupoid.classMap` and
`ValuedGroupoid.classMap_injective` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`);
`GroupoidOver` with its fields `proj` and `degree`, and `MapOver` with its field `functor`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); `GroupoidOver.sum`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSums.lean`); `GroupoidOver.classesOver` and
`GroupoidOver.characterSeries` (`TranscendentalSyntaxMathlib/Algebra/Characters.lean`);
`GroupoidPolynomial` (`TranscendentalSyntaxMathlib/Algebra/GroupoidPolynomials.lean`);
`GroupoidPolynomial.Extension` and `GroupoidPolynomial.Extension.over`
(`TranscendentalSyntaxMathlib/Algebra/PolynomialExtensions.lean`);
`GroupoidPolynomial.LocallyFinite` (`TranscendentalSyntaxMathlib/Algebra/ExtensionShapes.lean`);
and `GroupoidOver.image_classMap_classesOver`, `GroupoidPolynomial.Extension.meets`,
`GroupoidPolynomial.Extension.finite_meets` and `GroupoidPolynomial.meets_subset_congr`
(`TranscendentalSyntaxMathlib/Algebra/ContextCounts.lean`). No core declaration is used.
-/

open CategoryTheory

universe u v u' v' u'' v'' u''' v''' w

namespace Contraction

/-! ## Counting by supports -/

/-- **Gluing bijections fibre by fibre**: two types with maps to `ι` whose fibres over each `i`
are in bijection are in bijection. -/
theorem nonempty_equiv_of_fibres {α β ι : Type*} (f : α → ι) (g : β → ι)
    (h : ∀ i, Nonempty ({a // f a = i} ≃ {b // g b = i})) : Nonempty (α ≃ β) :=
  ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun i => (h i).some).trans (Equiv.sigmaFiberEquiv g))⟩

section Supports

variable {α β ι : Type*}

/-- The elements of support `T` are finitely many when those of support in `T` are. -/
theorem finite_support_eq (f : α → Finset ι) (T : Finset ι) [Finite {a // f a ⊆ T}] :
    Finite {a // f a = T} :=
  Finite.of_injective _
    (Subtype.impEmbedding (fun a => f a = T) (fun a => f a ⊆ T) fun a ha => by rw [ha]).injective

/-- **Counting by supports**: the elements whose support, a finite subset of `ι`, lies in `T`, when
finitely many, are as many as the sum over the subsets `T'` of `T` of the numbers of elements of
support `T'`. -/
theorem natCard_support_subset_eq_sum (f : α → Finset ι) (T : Finset ι)
    [Finite {a // f a ⊆ T}] :
    Nat.card {a // f a ⊆ T} = ∑ T' ∈ T.powerset, Nat.card {a // f a = T'} := by
  let φ : {a // f a ⊆ T} → T.powerset := fun a => ⟨f a.1, Finset.mem_powerset.2 a.2⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv φ), Nat.card_sigma,
    ← Finset.sum_coe_sort T.powerset]
  refine Finset.sum_congr rfl fun T' _ => Nat.card_congr ?_
  exact (Equiv.subtypeEquivRight fun a => Subtype.ext_iff).trans
    (Equiv.subtypeSubtypeEquivSubtype fun {a} (h : f a = T') => by
      rw [h]
      exact Finset.mem_powerset.1 T'.2)

/-- **Bijections from counts by supports**: two types with maps to the finite subsets of `ι` are in
bijection, support by support, when for every finite `T` they have finitely many elements of
support in `T`, and as many: the numbers of elements of each support agree by strong induction,
an inclusion and exclusion on finite numbers. -/
theorem nonempty_equiv_of_natCard_support_subset (f : α → Finset ι) (g : β → Finset ι)
    (hf : ∀ T, Finite {a // f a ⊆ T}) (hg : ∀ T, Finite {b // g b ⊆ T})
    (h : ∀ T, Nat.card {a // f a ⊆ T} = Nat.card {b // g b ⊆ T}) : Nonempty (α ≃ β) := by
  classical
  have key (T : Finset ι) : Nat.card {a // f a = T} = Nat.card {b // g b = T} := by
    induction T using Finset.strongInduction with
    | H T ih =>
      have := hf T
      have := hg T
      have e := h T
      rw [natCard_support_subset_eq_sum f T, natCard_support_subset_eq_sum g T,
        ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self T),
        ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self T),
        Finset.sum_congr rfl fun T' hT' => ih T' (Finset.ssubset_iff_subset_ne.2
          ⟨Finset.mem_powerset.1 (Finset.mem_erase.1 hT').2, (Finset.mem_erase.1 hT').1⟩)] at e
      exact Nat.add_right_cancel e
  refine nonempty_equiv_of_fibres f g fun T => ?_
  have := hf T
  have := hg T
  have := finite_support_eq f T
  have := finite_support_eq g T
  exact Finite.card_eq.1 (key T)

end Supports

/-! ## Classes over `K` along an equivalence -/

namespace GroupoidOver

variable {B : Type u} [Groupoid.{v} B] {W : Type w} {Y : Type u'} [Groupoid.{v'} Y]
  {Y' : Type u''} [Groupoid.{v''} Y'] {X : GroupoidOver B W Y} {X' : GroupoidOver B W Y'}

/-- **An equivalence over `B` that keeps degrees gives a bijection between the classes** of degree
`n` over `K`, by the classes of its functor. -/
noncomputable def classesOverEquiv (φ : MapOver X X') [φ.functor.IsEquivalence]
    (hn : ∀ y, X'.degree (φ.functor.obj y) = X.degree y) (n : ℕ) (K : B) :
    X.classesOver n K ≃ X'.classesOver n K :=
  (Equiv.Set.imageOfInjOn _ _ ValuedGroupoid.classMap_injective.injOn).trans
    (Set.equivOfEq (by
      rw [image_classMap_classesOver φ hn n K]
      ext κ'
      exact and_iff_left (Functor.EssSurj.mem_essImage (F := φ.functor) _)))

end GroupoidOver

/-! ## Counts beside any context, as cardinals -/

namespace GroupoidPolynomial

variable {I : Type u} [Groupoid.{v} I] {J : Type u'} [Groupoid.{v'} J]
  {F : GroupoidPolynomial.{u'', v'', w} I J} {W : Type*} [CommMonoid W] {Y : Type u'''}
  [Groupoid.{v'''} Y] {Y' : Type*} [Groupoid Y'] {X : GroupoidOver I W Y}
  {X' : GroupoidOver I W Y'} {Q : Type*} [Groupoid Q] {Z : GroupoidOver I W Q}

variable (Z) in
/-- The classes of degree `n` over `K` of `Ext_F(X + Z)` whose set of met classes, as a finite set,
lies in `T` are those that meet only classes of `T`. -/
noncomputable def meetsSubsetEquiv (X : GroupoidOver I W Y) (n : ℕ) (K : J)
    (T : Finset (IsoClasses Q)) :
    {κ : (Extension.over F (X.sum Z)).classesOver n K //
      (Extension.finite_meets κ.1.out).toFinset ⊆ T} ≃
      {κ | κ ∈ (Extension.over F (X.sum Z)).classesOver n K ∧ κ.out.meets ⊆ ↑T} :=
  (Equiv.subtypeEquivRight fun _ => Set.Finite.toFinset_subset).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _
      fun κ : IsoClasses (F.Extension (X.sum Z).proj) => κ.out.meets ⊆ ↑T)

variable [∀ K K' : I, Finite (K ⟶ K')] [∀ K K' : J, Finite (K ⟶ K')]

/-- **Corollary "Factoring"(2)**, abstract form, with the counts as cardinals: for a locally finite
polynomial `F` and two groupoids `X` and `X'` over `I` with degrees at least `1`, finitely many
classes of each degree and the same character, the classes of degree `n` over `K` of
`Ext_F(X + Z)` and of `Ext_F(X' + Z)` are in bijection, for every groupoid `Z` over `I` with degrees
at least `1`, finite in each degree or not. -/
theorem nonempty_equiv_classesOver_over_sum (hF : F.LocallyFinite)
    [∀ x x' : Y, Finite (x ⟶ x')] [∀ x x' : Y', Finite (x ⟶ x')] [∀ q q' : Q, Finite (q ⟶ q')]
    (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite) (h1 : ∀ x, 1 ≤ X.degree x)
    (hX' : ∀ n, {κ : IsoClasses Y' | X'.degree κ.out = n}.Finite) (h1' : ∀ x, 1 ≤ X'.degree x)
    (hZ1 : ∀ q, 1 ≤ Z.degree q) (h : X.characterSeries = X'.characterSeries) (n : ℕ) (K : J) :
    Nonempty ((Extension.over F (X.sum Z)).classesOver n K ≃
      (Extension.over F (X'.sum Z)).classesOver n K) := by
  classical
  refine nonempty_equiv_of_natCard_support_subset
    (fun κ : (Extension.over F (X.sum Z)).classesOver n K =>
      (Extension.finite_meets κ.1.out).toFinset)
    (fun κ : (Extension.over F (X'.sum Z)).classesOver n K =>
      (Extension.finite_meets κ.1.out).toFinset) (fun T => ?_) (fun T => ?_) (fun T => ?_)
  · have := (meets_subset_congr hF hX h1 hX' h1' hZ1 h n K T.finite_toSet).1.to_subtype
    exact Finite.of_equiv _ (meetsSubsetEquiv Z X n K T).symm
  · have := (meets_subset_congr hF hX h1 hX' h1' hZ1 h n K T.finite_toSet).2.1.to_subtype
    exact Finite.of_equiv _ (meetsSubsetEquiv Z X' n K T).symm
  · obtain ⟨hf, hf', hc⟩ := meets_subset_congr hF hX h1 hX' h1' hZ1 h n K T.finite_toSet
    rw [Nat.card_congr (meetsSubsetEquiv Z X n K T), Nat.card_congr (meetsSubsetEquiv Z X' n K T),
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact_mod_cast (hf.cast_ncard_eq.trans hc).trans hf'.cast_ncard_eq.symm

end GroupoidPolynomial

end Contraction
