import TranscendentalSyntaxMathlib.Algebra.FibredCardinality
import TranscendentalSyntaxMathlib.ContractionSystems.ComparingSelections

/-!
# Markings

Paper I (Structure) at main 3bba7dd3, Section 4.3: the last sentence of Proposition 4.20(2)
(*Comparing selections*, `staging:prop:compare`, STR-402), with the proof of its appendix, for every
contraction system that satisfies (C2), selections with marks in `ℕ` and groupoids `X` over `R_k`.
For an object `Δ` of `Int_{|σ|}(X)`, the groupoid of the pairs of an object `Γ` of `Int_σ(X)` and
an isomorphism `ξ : U_σ(Γ) → Δ` is equivalent to the discrete groupoid on the markings of `Δ`, by
moving the marks along `ξ`; and `∑_{[Γ]} 1/|Aut(Γ)| = N_σ(Δ)/|Aut(Δ)|`, over the classes with
`U_σ(Γ) ≅ Δ`.

* `Execution.Marking`: a marking for `σ` of an object `Δ` of `Int_{|σ|}(X)`, a mark
  `d(λ) ∈ {1, …, n(λ)}` on each link `λ` of `Δ`. `Execution.markingCount`: their number
  `N_σ(Δ) := ∏_λ n(λ)` (`Execution.natCard_marking`). `Execution.mark`: `(Δ, d)`, `Δ` with the
  marks `d`, an object of `Int_σ(X)` with `U_σ(Δ, d) = Δ` (`Execution.forgetMarks_mark`).
* `Execution.moveMarks`: the marks `c` of `Γ` moved along `ξ : U_σ(Γ) → Δ`, the marking `c ∘ ξ⁻¹`
  of `Δ`; `Execution.toMark`: `ξ` as a morphism `Γ → (Δ, c ∘ ξ⁻¹)` of `Int_σ(X)`;
  `moveMarks_comp`: moving the marks along `U_σ(ζ) ≫ ξ'` is moving them along `ξ'`.
* `pairsToMarkings`: moving the marks along `ξ`, a functor from the groupoid of the pairs
  `(Γ, ξ)` to the discrete groupoid on the markings of `Δ`. **Proposition 4.20(2)**: it is an
  equivalence (`pairsToMarkings_isEquivalence`, `pairsEquivMarkings`), being faithful, full and
  essentially surjective, each marking `d` being the image of `((Δ, d), id)`.
* `liftsMorphisms_forgetMarks`: `U_σ` lifts every morphism `ξ : U_σ(Γ) → Δ` to `Execution.toMark`.
  The fibre of `U_σ` over `Δ` has at most one morphism between two objects, and its classes are
  the markings of `Δ` (`fiberClassesEquiv`); `tsum_div_natCard_fiber`: they add up to `N_σ(Δ)`.
* `tsum_one_div_natCard_forgetMarks`: **Proposition 4.20(2)**,
  `∑_{[Γ]} 1/|Aut(Γ)| = N_σ(Δ)/|Aut(Δ)|`, by Lemma "Fibred cardinality" for `U_σ`
  (`tsum_preimage_classMap`); `finite_classMap_preimage`: the sum has finitely many terms.

Readings of the paper's text:
* The groupoid of the pairs `(Γ, ξ)`, with the morphisms `ζ : Γ → Γ'` such that
  `ξ' ∘ U_σ(ζ) = ξ`, is Mathlib's `CostructuredArrow U_σ Δ`, whose morphisms `ζ` satisfy
  `U_σ(ζ) ≫ ξ' = ξ`. Its every morphism is invertible (`isGroupoid_costructuredArrow`), and so is
  every `ξ`, a morphism of the groupoid `Int_{|σ|}(X)`.
* `|Aut(Γ)|` is the number of morphisms `Γ → Γ` of the groupoid. The classes with `U_σ(Γ) ≅ Δ`
  are those that `U_σ` sends to the class of `Δ`. The sum is the unordered sum in `[0, ∞]`; it has
  finitely many terms (`finite_classMap_preimage`), so it is the paper's finite sum.

The proofs are the paper's. The paper's orbit-stabiliser count for the action of `Aut(Δ)` on the
markings is the proof of Lemma "Fibred cardinality" for a functor that lifts morphisms, applied to
`U_σ`, whose fibre over `Δ` is discrete on the markings.

The package declarations used are `Selection` with its fields `marks` and `required`
(`TranscendentalSyntaxMathlib/Algebra/Selections.lean`); the field `proj` of `GroupoidOver`, the
fields `Obj`, `groupoid`, `finiteHom` and `over` of `GroupoidOver.Bundled` and the field `functor`
of `MapOver` (`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); `IsoClasses`, `isoClass`,
`isoClass_eq_iff`, `nonempty_hom_out` and `ValuedGroupoid.classMap`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`); `LiftsMorphisms` with its
constructor, `exists_isoClass_eq`, `fiberGroupoid`, `fiberClassMap`, `overHom`, `overHom_fiberHom`
and `tsum_preimage_classMap` (`TranscendentalSyntaxMathlib/Algebra/FibredCardinality.lean`); the
fields `Index`, `fintype`, `decEq` and `member` of `IndexedFamily` and its groupoid instance
(`TranscendentalSyntaxMathlib/Algebra/IndexedFamilies.lean`); `IndexedFamily.FamConnected`
(`TranscendentalSyntaxMathlib/Algebra/FamilyComponents.lean`); `ContractionSystem` with its fields
`typ` and `contract`, `IsMatching`, `Natural`, `Configurations` with its fields `S`, `finite` and
`C` and its groupoid instance, `ConfigurationHom.toEquiv`, `id_toEquiv`,
`ContractionSystem.GroupoidOver`, `Unmatched`, `Unmatched.mem_map_sym2Equiv` and `sym2Equiv`
(`TranscendentalSyntaxMathlib/ContractionSystems/PartialSystems.lean`); `Marked` with its
constructor and its fields `y`, `N`, `c`, `res`, `isMatching`, `contract_eq`, `complete`, `one_le`
and `le_marks`, `Marked.Hom` with its constructor and its fields `base`, `map_N` and `map_c`,
`Marked.ext`, `Marked.hom_ext`, `pairTypes` and `pairTypes_toEquiv`
(`TranscendentalSyntaxMathlib/ContractionSystems/MarkedMatchings.lean`); `Family.Pos`,
`GroupoidOver.positionsFunctor`, `fam`, `Execution` with its constructor, its fields `toMarked` and
`connected` and its groupoid instance, and `int`
(`TranscendentalSyntaxMathlib/ContractionSystems/Families.lean`); `Execution.ext`
(`TranscendentalSyntaxMathlib/ContractionSystems/MapsAndEquivalences.lean`); and
`Selection.support`, `Execution.forgetMarks`, `Execution.c_eq_one`, `forgetMarks` and
`forgetMarks_faithful` (`TranscendentalSyntaxMathlib/ContractionSystems/ComparingSelections.lean`).
No core declaration is used.
-/

open CategoryTheory
open scoped ENNReal

universe u v w w' x x'

namespace Contraction

/-- The costructured arrows of a functor out of a category whose morphisms are all invertible
form such a category: the projection to it reflects isomorphisms. -/
instance isGroupoid_costructuredArrow {C : Type*} [Category C] [IsGroupoid C] {D : Type*}
    [Category D] (S : C ⥤ D) (T : D) : IsGroupoid (CostructuredArrow S T) :=
  isGroupoid_of_reflects_iso (CostructuredArrow.proj S T)

/-- `f = 𝟙 ≫ f ≫ g` when `g` is an identity. -/
private theorem eq_id_comp_comp_of_eq_id {C : Type*} [Category C] {a d : C} (f : a ⟶ d)
    {g : d ⟶ d} (hg : g = 𝟙 d) : f = 𝟙 a ≫ f ≫ g := by
  rw [hg, Category.id_comp, Category.comp_id]

/-- `(f ≫ g ≫ b⁻¹) ≫ b = f` in a groupoid when `g` is an identity. -/
private theorem comp_comp_inv_comp_of_eq_id {C : Type*} [Groupoid C] {a d a' : C} (f : a ⟶ d)
    {g : d ⟶ d} (hg : g = 𝟙 d) (b : a' ⟶ d) : (f ≫ g ≫ Groupoid.inv b) ≫ b = f := by
  rw [hg, Category.id_comp, Category.assoc, Groupoid.inv_comp, Category.comp_id]

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  {K : ContractionSystem Sym Ty Conf} {σ : Selection ℕ Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-! ## Markings -/

/-- **A marking for `σ`** of an object `Δ` of `Int_{|σ|}(X)` (Paper I, before Proposition 4.20,
`staging:prop:compare`): a mark `d(λ) ∈ {1, …, n(λ)}` on each link `λ` of `Δ`, and `0` on the
other pairs of positions. -/
@[ext]
structure Execution.Marking (Δ : Execution σ.support X) where
  /-- The marks. -/
  c : Sym2 Δ.toMarked.y.Pos → ℕ
  /-- A link has a mark at least `1`. -/
  one_le : ∀ t ∈ Δ.toMarked.N, 1 ≤ c t
  /-- A link `λ` has a mark at most `n(λ)`. -/
  le_marks : ∀ t ∈ Δ.toMarked.N,
    c t ≤ σ.marks (K.pairTypes ((fam X).over.proj.obj Δ.toMarked.y).C t)
  /-- The other pairs of positions have the mark `0`. -/
  eq_zero : ∀ t ∉ Δ.toMarked.N, c t = 0

/-- **The number of markings** `N_σ(Δ) := ∏_λ n(λ)` of an object `Δ` of `Int_{|σ|}(X)`, the
product over its links `λ`. -/
noncomputable def Execution.markingCount (Δ : Execution σ.support X) : ℕ :=
  ∏ t ∈ Δ.toMarked.N, σ.marks (K.pairTypes ((fam X).over.proj.obj Δ.toMarked.y).C t)

open Classical in
/-- A marking of `Δ` is a choice of a mark in `{1, …, n(λ)}` for each link `λ`. -/
noncomputable def Execution.markingEquiv (Δ : Execution σ.support X) :
    Δ.Marking ≃ ∀ t : Δ.toMarked.N,
      Set.Icc 1 (σ.marks (K.pairTypes ((fam X).over.proj.obj Δ.toMarked.y).C t.1)) where
  toFun d t := ⟨d.c t.1, d.one_le t.1 t.2, d.le_marks t.1 t.2⟩
  invFun f :=
    { c := fun t => if h : t ∈ Δ.toMarked.N then (f ⟨t, h⟩).1 else 0
      one_le := fun t ht => by
        rw [dite_eq_left ht]
        exact (f ⟨t, ht⟩).2.1
      le_marks := fun t ht => by
        rw [dite_eq_left ht]
        exact (f ⟨t, ht⟩).2.2
      eq_zero := fun t ht => by rw [dite_eq_right ht] }
  left_inv d := by
    ext t
    dsimp only
    split_ifs with ht
    · rfl
    · exact (d.eq_zero t ht).symm
  right_inv f := by
    funext t
    exact Subtype.ext (dite_eq_left t.2)

/-- An object of `Int_{|σ|}(X)` has finitely many markings. -/
instance Execution.finite_marking (Δ : Execution σ.support X) : Finite Δ.Marking :=
  Finite.of_equiv _ Δ.markingEquiv.symm

/-- `Δ` has `N_σ(Δ) = ∏_λ n(λ)` markings. -/
theorem Execution.natCard_marking (Δ : Execution σ.support X) :
    Nat.card Δ.Marking = Δ.markingCount := by
  rw [Nat.card_congr Δ.markingEquiv, Nat.card_pi, Execution.markingCount,
    ← Finset.prod_coe_sort Δ.toMarked.N]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_Icc, Nat.card_Icc, Nat.add_sub_cancel]

/-- `(Δ, d)`: the object `Δ` of `Int_{|σ|}(X)` with the marks `d`, an object of `Int_σ(X)`. -/
def Execution.mark (Δ : Execution σ.support X) (d : Δ.Marking) : Execution σ X where
  toMarked :=
    { y := Δ.toMarked.y
      N := Δ.toMarked.N
      c := d.c
      res := Δ.toMarked.res
      isMatching := Δ.toMarked.isMatching
      contract_eq := Δ.toMarked.contract_eq
      complete := Δ.toMarked.complete
      one_le := d.one_le
      le_marks := d.le_marks
      eq_zero := d.eq_zero }
  connected := Δ.connected

/-- `U_σ(Δ, d) = Δ`. -/
theorem Execution.forgetMarks_mark (Δ : Execution σ.support X) (d : Δ.Marking) :
    (Δ.mark d).forgetMarks = Δ :=
  Execution.ext <| Marked.ext rfl HEq.rfl <| heq_of_eq <| funext fun t => by
    show min (d.c t) 1 = Δ.toMarked.c t
    by_cases ht : t ∈ Δ.toMarked.N
    · rw [Δ.c_eq_one ht]
      have := d.one_le t ht
      omega
    · have h1 := d.eq_zero t ht
      have h3 := Δ.toMarked.eq_zero t ht
      omega

/-- The morphism of families of an `eqToHom` of executions. -/
theorem Execution.eqToHom_base {σ : Selection ℕ Ty} {e e' : Execution σ X} (h : e = e') :
    Marked.Hom.base (eqToHom h) = eqToHom (congrArg Marked.y (congrArg Execution.toMarked h)) := by
  subst h
  rfl

/-- The morphism of families of `U_σ(Δ, d) = Δ` is the identity. -/
theorem Execution.base_eqToHom_forgetMarks_mark (Δ : Execution σ.support X) (d : Δ.Marking) :
    Marked.Hom.base (eqToHom (Δ.forgetMarks_mark d)) = 𝟙 Δ.toMarked.y :=
  (Execution.eqToHom_base _).trans (eqToHom_refl _ _)

/-- The morphism of families of `(Δ, d) = (Δ, d')` is the identity. -/
theorem Execution.base_eqToHom_mark (Δ : Execution σ.support X) {d d' : Δ.Marking}
    (h : Δ.mark d = Δ.mark d') : Marked.Hom.base (eqToHom h) = 𝟙 Δ.toMarked.y :=
  (Execution.eqToHom_base _).trans (eqToHom_refl _ _)

/-! ## Moving marks -/

/-- **Moving the marks** of an object `Γ` of `Int_σ(X)` along a morphism `ξ : U_σ(Γ) → Δ`: the
marking `c ∘ ξ⁻¹` of `Δ`, with `c` the marks of `Γ`. -/
noncomputable def Execution.moveMarks {Γ : Execution σ X} {Δ : Execution σ.support X}
    (ξ : Γ.forgetMarks ⟶ Δ) : Δ.Marking where
  c t := Γ.toMarked.c (Sym2.map ((fam X).over.proj.map (Marked.Hom.base ξ)).toEquiv.symm t)
  one_le t ht := Γ.toMarked.one_le _ (by
    rw [← Marked.Hom.map_N ξ] at ht
    exact Unmatched.mem_map_sym2Equiv.1 ht)
  le_marks t ht := by
    have h := Γ.toMarked.le_marks _ (by
      rw [← Marked.Hom.map_N ξ] at ht
      exact Unmatched.mem_map_sym2Equiv.1 ht)
    refine h.trans_eq (congrArg σ.marks ?_)
    have h' := pairTypes_toEquiv ((fam X).over.proj.map (Marked.Hom.base ξ))
      (Sym2.map ((fam X).over.proj.map (Marked.Hom.base ξ)).toEquiv.symm t)
    rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id] at h'
    exact h'.symm
  eq_zero t ht := Γ.toMarked.eq_zero _ fun h => ht (by
    rw [← Marked.Hom.map_N ξ]
    exact Unmatched.mem_map_sym2Equiv.2 h)

/-- `ξ : U_σ(Γ) → Δ` as a morphism `Γ → (Δ, c ∘ ξ⁻¹)` of `Int_σ(X)`. -/
noncomputable def Execution.toMark {Γ : Execution σ X} {Δ : Execution σ.support X}
    (ξ : Γ.forgetMarks ⟶ Δ) : Γ ⟶ Δ.mark (Execution.moveMarks ξ) :=
  let g : Marked.Hom Γ.forgetMarks.toMarked Δ.toMarked := ξ
  (⟨g.base, g.map_N, fun t => congrArg Γ.toMarked.c
      ((sym2Equiv ((fam X).over.proj.map g.base).toEquiv).left_inv t)⟩ :
    Marked.Hom Γ.toMarked (Δ.mark (Execution.moveMarks ξ)).toMarked)

/-- A pair of positions moved back along a morphism `g` of `R_k` that is an identity stays in
place. -/
theorem sym2_map_toEquiv_symm_of_eq_id {C : K.Configurations} {g : C ⟶ C} (hg : g = 𝟙 C)
    (t : Sym2 C.S) : Sym2.map g.toEquiv.symm t = t := by
  subst hg
  rw [id_toEquiv, Equiv.refl_symm, Equiv.coe_refl, Sym2.map_id, id]

/-- A pair of positions moved back along a morphism `g = a ≫ b` of `R_k` is moved back along `b`,
then along `a`. -/
theorem sym2_map_toEquiv_symm_of_eq_comp {C C' C'' : K.Configurations} {g : C ⟶ C''}
    (a : C ⟶ C') (b : C' ⟶ C'') (hg : g = a ≫ b) (t : Sym2 C''.S) :
    Sym2.map g.toEquiv.symm t = Sym2.map a.toEquiv.symm (Sym2.map b.toEquiv.symm t) := by
  subst hg
  rw [Sym2.map_map]
  congr 1

/-- Moving the marks along the identity of `U_σ(Γ)` gives back `Γ`: `(U_σ(Γ), c) = Γ`. -/
theorem Execution.mark_moveMarks_id (Γ : Execution σ X) :
    Γ.forgetMarks.mark (Execution.moveMarks (𝟙 Γ.forgetMarks)) = Γ :=
  Execution.ext <| Marked.ext rfl HEq.rfl <| heq_of_eq <| funext fun t =>
    congrArg Γ.toMarked.c
      (sym2_map_toEquiv_symm_of_eq_id ((fam X).over.proj.map_id Γ.toMarked.y) t)

/-- Moving the marks of `(Δ, d)` along `U_σ(Δ, d) = Δ` gives back `d`. -/
theorem Execution.moveMarks_eqToHom (Δ : Execution σ.support X) (d : Δ.Marking) :
    Execution.moveMarks (eqToHom (Δ.forgetMarks_mark d)) = d := by
  ext t
  show (Δ.mark d).toMarked.c (Sym2.map ((fam X).over.proj.map
    (Marked.Hom.base (eqToHom (Δ.forgetMarks_mark d)) :)).toEquiv.symm t) = d.c t
  rw [Execution.base_eqToHom_forgetMarks_mark]
  exact congrArg d.c (sym2_map_toEquiv_symm_of_eq_id ((fam X).over.proj.map_id Δ.toMarked.y) t)

variable (h2 : K.Natural)

/-- Moving the marks along `U_σ(f) ≫ ξ` is moving them along `ξ`: morphisms of `Int_σ(X)` keep
marks. -/
theorem moveMarks_comp {Γ Γ' : Execution σ X} {Δ : Execution σ.support X} (f : Γ ⟶ Γ')
    (ξ : Γ'.forgetMarks ⟶ Δ) :
    Execution.moveMarks ((forgetMarks h2).functor.map f ≫ ξ) = Execution.moveMarks ξ := by
  ext t
  exact (congrArg Γ.toMarked.c (sym2_map_toEquiv_symm_of_eq_comp _ _
      ((fam X).over.proj.map_comp (Marked.Hom.base f :) (Marked.Hom.base ξ :)) t)).trans
    ((Marked.Hom.map_c f _).symm.trans
    (congrArg Γ'.toMarked.c
      ((sym2Equiv ((fam X).over.proj.map (Marked.Hom.base f :)).toEquiv).right_inv _)))

/-! ## The groupoid of the pairs `(Γ, ξ)` -/

/-- **Moving the marks along `ξ`** (Proposition 4.20(2)): `(Γ, ξ) ↦ c ∘ ξ⁻¹`, a functor from the
groupoid of the pairs of an object `Γ` of `Int_σ(X)` and an isomorphism `ξ : U_σ(Γ) → Δ` to the
discrete groupoid on the markings of `Δ`. -/
noncomputable def pairsToMarkings (Δ : (int h2 σ.support X).Obj) :
    CostructuredArrow (forgetMarks h2 (σ := σ) (X := X)).functor Δ ⥤
      Discrete (Execution.Marking Δ) where
  obj p := ⟨Execution.moveMarks (Γ := p.left) (Δ := Δ) p.hom⟩
  map {p p'} ζ := Discrete.eqToHom (by
    show Execution.moveMarks (Γ := p.left) (Δ := Δ) p.hom =
      Execution.moveMarks (Γ := p'.left) (Δ := Δ) p'.hom
    rw [← CostructuredArrow.w ζ]
    exact moveMarks_comp h2 ζ.left p'.hom)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- `pairsToMarkings` is faithful: a morphism `ζ` of pairs is determined by `U_σ(ζ) = ξ ≫ ξ'⁻¹`,
and `U_σ` is faithful. -/
instance pairsToMarkings_faithful (Δ : (int h2 σ.support X).Obj) :
    (pairsToMarkings h2 Δ).Faithful where
  map_injective {_ p'} {ζ₁ ζ₂} _ := CostructuredArrow.hom_ext _ _ <|
    (forgetMarks h2).functor.map_injective <|
      (cancel_mono p'.hom).1 ((CostructuredArrow.w ζ₁).trans (CostructuredArrow.w ζ₂).symm)

/-- `pairsToMarkings` is full: when `(Γ, ξ)` and `(Γ', ξ')` give the same marking, `ξ ≫ ξ'⁻¹` is
a morphism `Γ → Γ'` of `Int_σ(X)`. -/
instance pairsToMarkings_full (Δ : (int h2 σ.support X).Obj) :
    (pairsToMarkings h2 Δ).Full where
  map_surjective {p p'} g := by
    have h : Execution.moveMarks (Γ := p.left) (Δ := Δ) p.hom =
        Execution.moveMarks (Γ := p'.left) (Δ := Δ) p'.hom :=
      Discrete.eq_of_hom g
    refine ⟨CostructuredArrow.homMk
      (Execution.toMark (Γ := p.left) p.hom ≫ eqToHom (congrArg (Execution.mark Δ) h) ≫
        Groupoid.inv (Execution.toMark (Γ := p'.left) p'.hom)) ?_, Subsingleton.elim _ _⟩
    exact Marked.hom_ext (comp_comp_inv_comp_of_eq_id (Marked.Hom.base p.hom :)
      (Execution.base_eqToHom_mark Δ (congrArg (Execution.mark Δ) h)) (Marked.Hom.base p'.hom :))

/-- `pairsToMarkings` is essentially surjective: a marking `d` is the image of `((Δ, d), id)`. -/
instance pairsToMarkings_essSurj (Δ : (int h2 σ.support X).Obj) :
    (pairsToMarkings h2 Δ).EssSurj where
  mem_essImage d := ⟨CostructuredArrow.mk (eqToHom (Execution.forgetMarks_mark Δ d.as) :
      (forgetMarks h2 (σ := σ) (X := X)).functor.obj (Execution.mark Δ d.as) ⟶ Δ),
    ⟨eqToIso (congrArg Discrete.mk (Execution.moveMarks_eqToHom Δ d.as))⟩⟩

/-- **Proposition 4.20(2)**: moving the marks along `ξ` is an equivalence from the groupoid of
the pairs `(Γ, ξ)` to the discrete groupoid on the markings of `Δ`. -/
instance pairsToMarkings_isEquivalence (Δ : (int h2 σ.support X).Obj) :
    (pairsToMarkings h2 Δ).IsEquivalence where

/-- **Proposition 4.20(2)**: for an object `Δ` of `Int_{|σ|}(X)`, the groupoid of the pairs of an
object `Γ` of `Int_σ(X)` and an isomorphism `ξ : U_σ(Γ) → Δ` is equivalent to the discrete
groupoid on the markings of `Δ`, by moving the marks along `ξ` (`pairsToMarkings`). -/
noncomputable def pairsEquivMarkings (Δ : (int h2 σ.support X).Obj) :
    CostructuredArrow (forgetMarks h2 (σ := σ) (X := X)).functor Δ ≌
      Discrete (Execution.Marking Δ) :=
  (pairsToMarkings h2 Δ).asEquivalence

/-! ## The sum over classes -/

/-- **`U_σ` lifts every morphism to every object over its source**: `ξ : U_σ(Γ) → Δ` lifts to
`ξ : Γ → (Δ, c ∘ ξ⁻¹)` (`Execution.toMark`). -/
instance liftsMorphisms_forgetMarks :
    LiftsMorphisms (forgetMarks h2 (σ := σ) (X := X)).functor where
  exists_lift _ {Δ} ξ := ⟨Execution.mark Δ (Execution.moveMarks ξ), Execution.toMark ξ,
    IsHomLift.of_fac _ _ _ rfl (Execution.forgetMarks_mark Δ _) (Marked.hom_ext
      (eq_id_comp_comp_of_eq_id (Marked.Hom.base ξ :)
        (Execution.base_eqToHom_forgetMarks_mark Δ (Execution.moveMarks ξ))))⟩

/-- The fibre of `U_σ` over `Δ` has at most one morphism from one object to another: a morphism
of the fibre lies over the identity of `Δ`, and `U_σ` is faithful. -/
instance subsingleton_fiber_forgetMarks (Δ : (int h2 σ.support X).Obj)
    (a b : (forgetMarks h2 (σ := σ) (X := X)).functor.Fiber Δ) : Subsingleton (a ⟶ b) :=
  ⟨fun φ φ' => by
    have h := (overHom_fiberHom φ).trans (overHom_fiberHom φ').symm
    rw [overHom, overHom, cancel_epi, cancel_mono] at h
    exact Functor.Fiber.hom_ext ((forgetMarks h2).functor.map_injective h)⟩

/-- **The classes of the fibre** of `U_σ` over `Δ` are the markings of `Δ`: `d ↦ [(Δ, d)]`. -/
noncomputable def fiberClassesEquiv (Δ : (int h2 σ.support X).Obj) :
    Execution.Marking Δ ≃ IsoClasses ((forgetMarks h2 (σ := σ) (X := X)).functor.Fiber Δ) :=
  Equiv.ofBijective (fun d => isoClass ⟨Execution.mark Δ d, Execution.forgetMarks_mark Δ d⟩)
    ⟨fun d d' h => by
      obtain ⟨φ⟩ := isoClass_eq_iff.1 h
      have h0 : (forgetMarks h2).functor.map φ.1 ≫ eqToHom (Execution.forgetMarks_mark Δ d') =
          eqToHom (Execution.forgetMarks_mark Δ d) :=
        ((eqToHom_comp_iff _ _ _).1 (overHom_fiberHom φ)).trans (Category.comp_id _)
      calc d = Execution.moveMarks (eqToHom (Execution.forgetMarks_mark Δ d)) :=
            (Execution.moveMarks_eqToHom Δ d).symm
        _ = Execution.moveMarks ((forgetMarks h2).functor.map φ.1 ≫
            eqToHom (Execution.forgetMarks_mark Δ d')) :=
          (congrArg (Execution.moveMarks (Γ := Execution.mark Δ d) (Δ := Δ)) h0).symm
        _ = Execution.moveMarks (eqToHom (Execution.forgetMarks_mark Δ d')) :=
            moveMarks_comp h2 φ.1 _
        _ = d' := Execution.moveMarks_eqToHom Δ d',
    fun μ => by
      obtain ⟨⟨Γ, hΓ⟩⟩ := μ
      subst hΓ
      exact ⟨Execution.moveMarks (𝟙 (Execution.forgetMarks Γ)),
        congrArg isoClass (Subtype.ext (Execution.mark_moveMarks_id Γ))⟩⟩

/-- **The classes of the fibre of `U_σ` over `Δ`**, each counted with `f/|Aut|`, add up to
`N_σ(Δ) c` when `f` is `c` on the fibre: each class has one automorphism. -/
theorem tsum_div_natCard_fiber (Δ : (int h2 σ.support X).Obj) (f : (int h2 σ X).Obj → ℝ≥0∞)
    {c : ℝ≥0∞} (hf : ∀ a : (forgetMarks h2 (σ := σ) (X := X)).functor.Fiber Δ, f a.1 = c) :
    ∑' μ : IsoClasses ((forgetMarks h2 (σ := σ) (X := X)).functor.Fiber Δ),
      f μ.out.1 / Nat.card (μ.out ⟶ μ.out) = Execution.markingCount Δ * c := by
  have h1 : ∀ μ : IsoClasses ((forgetMarks h2 (σ := σ) (X := X)).functor.Fiber Δ),
      f μ.out.1 / Nat.card (μ.out ⟶ μ.out) = c := fun μ => by
    rw [hf, (Nat.card_eq_one_iff_unique (α := μ.out ⟶ μ.out)).2 ⟨inferInstance, ⟨𝟙 _⟩⟩,
      Nat.cast_one, div_one]
  have := Execution.finite_marking (σ := σ) (X := X) Δ
  have : Finite (IsoClasses ((forgetMarks h2 (σ := σ) (X := X)).functor.Fiber Δ)) :=
    Finite.of_equiv _ (fiberClassesEquiv h2 Δ)
  rw [tsum_congr h1, ENNReal.tsum_const, ENat.card_eq_coe_natCard,
    ← Nat.card_congr (fiberClassesEquiv h2 Δ), Execution.natCard_marking Δ, ENat.toENNReal_coe]

/-- **Proposition 4.20(2)**, the sum over classes: for an object `Δ` of `Int_{|σ|}(X)`, the
classes `[Γ]` of `Int_σ(X)` with `U_σ(Γ) ≅ Δ` satisfy `∑_{[Γ]} 1/|Aut(Γ)| = N_σ(Δ)/|Aut(Δ)|`,
read in `[0, ∞]`. -/
theorem tsum_one_div_natCard_forgetMarks (Δ : (int h2 σ.support X).Obj) :
    ∑' κ : ValuedGroupoid.classMap (forgetMarks h2 (σ := σ) (X := X)).functor ⁻¹' {isoClass Δ},
      1 / (Nat.card (κ.1.out ⟶ κ.1.out) : ℝ≥0∞) =
        Execution.markingCount Δ / Nat.card (Δ ⟶ Δ) := by
  have h := tsum_preimage_classMap (π := (forgetMarks h2 (σ := σ) (X := X)).functor)
    (fun _ => 1) (fun _ => rfl) Δ
  have h' := tsum_div_natCard_fiber h2 Δ (fun _ => (1 : ℝ≥0∞)) (fun _ => rfl)
  beta_reduce at h h'
  rw [h, h', mul_one]

/-- Finitely many classes `[Γ]` of `Int_σ(X)` have `U_σ(Γ) ≅ Δ`: those of the fibre over `Δ`,
which are the markings of `Δ`, meet them all. -/
theorem finite_classMap_preimage (Δ : (int h2 σ.support X).Obj) :
    (ValuedGroupoid.classMap (forgetMarks h2 (σ := σ) (X := X)).functor ⁻¹'
      {isoClass Δ}).Finite := by
  have := Execution.finite_marking (σ := σ) (X := X) Δ
  have : Finite (IsoClasses ((forgetMarks h2 (σ := σ) (X := X)).functor.Fiber Δ)) :=
    Finite.of_equiv _ (fiberClassesEquiv h2 Δ)
  refine Set.finite_coe_iff.1 (Finite.of_surjective
    (fiberClassMap (forgetMarks h2 (σ := σ) (X := X)).functor Δ) fun κ => ?_)
  obtain ⟨a, ha⟩ := exists_isoClass_eq κ.1 κ.2
  obtain ⟨φ⟩ := nonempty_hom_out a
  exact ⟨isoClass a, Subtype.ext ((isoClass_eq_iff.2 ⟨φ.1⟩).trans ha)⟩

end ContractionSystem

end Contraction
