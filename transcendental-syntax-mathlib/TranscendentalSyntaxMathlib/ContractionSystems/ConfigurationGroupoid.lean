import TranscendentalSyntaxMathlib.Algebra.FamilySeries
import TranscendentalSyntaxMathlib.ContractionSystems.ClassAlgebra

/-!
# Groupoids over the groupoid of configurations

Paper II (Algebra) at main 1bc4e5e9, Section 4.3: the groupoid `R_k` of the configurations of a
contraction system, the groupoids over it and their series `μ(Y)` in `Λ(𝕂)[[z]]`, and Lemma 4.6
(ALG-032), parts (1), *Copies*, and (4), *Equivalences*. `R_k`, the groupoids and the maps over it,
and the equivalences that keep weights and degrees, are those of Paper I (Structure) at main
1bc4e5e9: the paragraph "The groupoid of configurations" after Definition 4.4 (STR-047), and
Definition 5.2 (STR-086).

* `Configurations`, `ConfigurationHom`: `R_k`. Its objects are the configurations; a morphism
  `C → C'` is a bijection `s` of the positions of `C` onto those of `C'` with `s_* C = C'`, which
  here says that a permutation of `Pos` extends `s` and transports `C` to `C'`. It has finite
  hom-sets, and its classes are the classes `[C]` of configurations under transport that span
  `Λ(𝕂)` (`isoClass_eq_iff_classOf_eq`, `isoClassesEquiv`).
* `GroupoidOver`: a groupoid `Y` with a functor `p` to `R_k`, `p(y) = (S_y, C_y)`, a weight and a
  degree at each object. `GroupoidOver.toValued`: its valued groupoid, with the class `[C_y]` as
  value; `GroupoidOver.series`: `μ(Y) = ∑_{[y]} w(y)/|Aut y| z^{n(y)} C_y`, for `Pos` infinite,
  as the product of `Λ(𝕂)` needs.
* `MapOver`, `MapOver.Keeps`: the maps `(G, a)` over `R_k`, with `a : p ⇒ p' G`, and those that
  keep weights and degrees. `series_eq_of_equivalence` (Lemma 4.6(4)): an equivalence over `R_k`
  that keeps weights and degrees keeps the series. `series_eq_of_fullyFaithful` and
  `finiteInEachDegree_iff` ask less: a fully faithful, essentially surjective functor that keeps
  weights and degrees, with `C_y` isomorphic to `C'_{G y}` for each `y` and no naturality.
* `FiniteInEachDegree.families` and `seriesExp_series` (Lemma 4.6(1)): if `X` has degrees at
  least `1` and is finite in each degree, then `Fam(X)` is finite in each degree; if moreover `X`
  has finite hom-sets and the field has characteristic `0`, then `μ(Fam(X)) = e^{μ(X)}`, for `Pos`
  infinite. `Fam(X)` is the valued groupoid
  of families of `Algebra/FamilySeries.lean`, with the product of the classes `[C_{x_i}]` of the
  members as value: the class of the product of copies of the `C_{x_i}` on disjoint positions
  (`classOf_mul_classOf`). Its functor to `R_k` is not constructed; the series reads it only
  through that class.

The lemma is stated for the contraction systems of Paper I, whose contraction is partial; here
the system is a `LinearContractionSystem` (Paper II, Definition 3.1, ALG-013). Parts (1) and (4)
use only the configurations, their positions and their transports, which the two notions share,
and no axiom: (C2) is not needed for them.

The package declarations used are `LinearContractionSystem` with its field `positions`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`), `mem_positions_smul`
(`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`), `Classes`, `classOf`, `rep`,
`classOf_rep`, `classOf_eq_classOf_iff` and `ClassAlgebra`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`), `IsoClasses`, `isoClass`,
`isoClass_eq_iff`, `isoClass_out`, `ValuedGroupoid` with `series`, `coeff_series`, `Keeps`,
`series_eq_of_fullyFaithful` and `finiteInEachDegree_iff`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`), `ValuedGroupoid.families`,
`ValuedGroupoid.FiniteInEachDegree.families` and `ValuedGroupoid.seriesExp_series`
(`TranscendentalSyntaxMathlib/Algebra/FamilySeries.lean`), and `seriesExp`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v u' v'

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## The groupoid of configurations -/

/-- The objects of the groupoid of configurations `R_k`: the configurations. -/
structure Configurations (_ : LinearContractionSystem k Sym Ty Pos Conf) where
  /-- The configuration. -/
  conf : Conf

/-- A morphism `C → C'` of `R_k`: a bijection `s` from the positions of `C` to those of `C'` with
`s_* C = C'`, that is, carried by a permutation of `Pos` that extends it and transports `C` to
`C'`. -/
structure ConfigurationHom (C C' : K.Configurations) where
  /-- The bijection of positions. -/
  toEquiv : K.positions C.conf ≃ K.positions C'.conf
  exists_perm : ∃ π : Equiv.Perm Pos, (∀ p : K.positions C.conf, π p = toEquiv p) ∧
    π • C.conf = C'.conf

namespace ConfigurationHom

variable {K} {C C' C'' : K.Configurations}

theorem ext {f g : K.ConfigurationHom C C'} (h : f.toEquiv = g.toEquiv) : f = g := by
  obtain ⟨f, _⟩ := f
  obtain ⟨g, _⟩ := g
  cases h
  rfl

/-- The identity bijection. -/
def id (C : K.Configurations) : K.ConfigurationHom C C :=
  ⟨Equiv.refl _, 1, fun _ => rfl, one_smul _ _⟩

/-- The composite of two bijections. -/
def comp (f : K.ConfigurationHom C C') (g : K.ConfigurationHom C' C'') :
    K.ConfigurationHom C C'' :=
  ⟨f.toEquiv.trans g.toEquiv, by
    obtain ⟨π, hπ, hC⟩ := f.exists_perm
    obtain ⟨ρ, hρ, hC'⟩ := g.exists_perm
    refine ⟨ρ * π, fun p => ?_, by rw [mul_smul, hC, hC']⟩
    rw [Equiv.Perm.mul_apply, hπ p, hρ]
    rfl⟩

/-- The inverse bijection. -/
def symm (f : K.ConfigurationHom C C') : K.ConfigurationHom C' C :=
  ⟨f.toEquiv.symm, by
    obtain ⟨π, hπ, hC⟩ := f.exists_perm
    refine ⟨π⁻¹, fun q => ?_, by rw [← hC, inv_smul_smul]⟩
    rw [Equiv.Perm.inv_eq_iff_eq, hπ, Equiv.apply_symm_apply]⟩

end ConfigurationHom

/-- **The groupoid of configurations** `R_k`, with the configurations as objects and the
bijections of positions that transport them as morphisms. -/
instance : Groupoid K.Configurations where
  Hom C C' := K.ConfigurationHom C C'
  id C := ConfigurationHom.id C
  comp f g := f.comp g
  id_comp _ := ConfigurationHom.ext (Equiv.refl_trans _)
  comp_id _ := ConfigurationHom.ext (Equiv.trans_refl _)
  assoc _ _ _ := ConfigurationHom.ext (Equiv.trans_assoc _ _ _)
  inv f := f.symm
  inv_comp _ := ConfigurationHom.ext (Equiv.symm_trans_self _)
  comp_inv _ := ConfigurationHom.ext (Equiv.self_trans_symm _)

/-- `R_k` has finite hom-sets. -/
instance (C C' : K.Configurations) : Finite (C ⟶ C') :=
  Finite.of_injective (fun f : K.ConfigurationHom C C' => f.toEquiv) fun _ _ h =>
    ConfigurationHom.ext h

/-- The morphism `C → π • C` of `R_k` that a permutation of `Pos` gives. -/
def homOfPerm (π : Equiv.Perm Pos) (C : Conf) :
    K.ConfigurationHom ⟨C⟩ ⟨π • C⟩ :=
  ⟨π.subtypeEquiv fun _ => K.mem_positions_smul.symm, π, fun _ => rfl, rfl⟩

theorem nonempty_hom_iff {C C' : K.Configurations} :
    Nonempty (C ⟶ C') ↔ ∃ π : Equiv.Perm Pos, π • C.conf = C'.conf := by
  refine ⟨fun ⟨f⟩ => ?_, fun ⟨π, h⟩ => ?_⟩
  · obtain ⟨π, -, h⟩ := (f : K.ConfigurationHom C C').exists_perm
    exact ⟨π, h⟩
  · obtain ⟨C⟩ := C
    obtain ⟨C'⟩ := C'
    dsimp only at h
    subst h
    exact ⟨K.homOfPerm π C⟩

/-- The classes of `R_k` are the classes of configurations under transport. -/
theorem isoClass_eq_iff_classOf_eq {C C' : K.Configurations} :
    isoClass C = isoClass C' ↔ K.classOf C.conf = K.classOf C'.conf := by
  rw [isoClass_eq_iff, nonempty_hom_iff, eq_comm, classOf_eq_classOf_iff]

/-- The classes of `R_k` are the classes `[C]` that span the configuration algebra. -/
noncomputable def isoClassesEquiv : IsoClasses K.Configurations ≃ K.Classes where
  toFun κ := K.classOf κ.out.conf
  invFun x := isoClass (⟨K.rep x⟩ : K.Configurations)
  left_inv κ := by
    conv_rhs => rw [← isoClass_out κ]
    exact K.isoClass_eq_iff_classOf_eq.2 (K.classOf_rep _)
  right_inv x := by
    change K.classOf (isoClass (⟨K.rep x⟩ : K.Configurations)).out.conf = x
    rw [← K.classOf_rep x]
    exact (K.isoClass_eq_iff_classOf_eq.1 (isoClass_out _)).trans (by rw [K.classOf_rep])

/-! ## Groupoids over the groupoid of configurations -/

/-- **A groupoid over `R_k`**: a groupoid `Y` with a functor `p` to `R_k`, `p(y) = (S_y, C_y)`, a
weight `w(y)` in the field and a degree `n(y)` in `ℕ` for each object, equal on isomorphic
objects. -/
structure GroupoidOver (Y : Type u) [Groupoid.{v} Y] where
  /-- The functor `p` to `R_k`. -/
  proj : Y ⥤ K.Configurations
  /-- The weight `w(y)`. -/
  weight : Y → k
  /-- The degree `n(y)`. -/
  degree : Y → ℕ
  weight_eq_of_hom {y y' : Y} : (y ⟶ y') → weight y' = weight y
  degree_eq_of_hom {y y' : Y} : (y ⟶ y') → degree y' = degree y

namespace GroupoidOver

variable {K} {Y : Type u} [Groupoid.{v} Y] (X : K.GroupoidOver Y)

/-- The configuration `C_y` of an object. -/
def config (y : Y) : Conf := (X.proj.obj y).conf

theorem classOf_config_eq_of_hom {y y' : Y} (f : y ⟶ y') :
    K.classOf (X.config y') = K.classOf (X.config y) :=
  K.classOf_eq_classOf_iff.2 (K.nonempty_hom_iff.1 ⟨X.proj.map f⟩)

/-- Its valued groupoid: the weights, the degrees, and the classes `[C_y]` as values. -/
def toValued : ValuedGroupoid k K.Classes Y where
  weight := X.weight
  degree := X.degree
  value y := K.classOf (X.config y)
  weight_eq_of_hom := X.weight_eq_of_hom
  degree_eq_of_hom := X.degree_eq_of_hom
  value_eq_of_hom := X.classOf_config_eq_of_hom

/-- It is *finite in each degree* when it has finitely many classes of each degree. -/
def FiniteInEachDegree : Prop := X.toValued.FiniteInEachDegree

variable [Infinite Pos]

/-- **The series** `μ(Y) = ∑_{[y]} w(y)/|Aut y| z^{n(y)} C_y` in `Λ(𝕂)[[z]]`. -/
noncomputable def series : PowerSeries K.ClassAlgebra := X.toValued.series

theorem coeff_series (d : ℕ) :
    PowerSeries.coeff d X.series =
      ∑ᶠ (κ : IsoClasses Y) (_ : κ ∈ {κ : IsoClasses Y | X.degree κ.out = d}),
        MonoidAlgebra.single (K.classOf (X.config κ.out))
          (X.weight κ.out / Nat.card (κ.out ⟶ κ.out)) :=
  X.toValued.coeff_series d

end GroupoidOver

/-! ## Maps and equivalences over the groupoid of configurations -/

/-- **A map over `R_k`** `(G, a) : Y → Y'`: a functor `G` with a natural isomorphism
`a : p ⇒ p' G`. -/
structure MapOver {Y : Type u} [Groupoid.{v} Y] {Y' : Type u'} [Groupoid.{v'} Y']
    (X : K.GroupoidOver Y) (X' : K.GroupoidOver Y') where
  /-- The functor `G`. -/
  functor : Y ⥤ Y'
  /-- The natural isomorphism `a : p ⇒ p' G`. -/
  iso : X.proj ≅ functor ⋙ X'.proj

namespace MapOver

variable {K} {Y : Type u} [Groupoid.{v} Y] {Y' : Type u'} [Groupoid.{v'} Y']
  {X : K.GroupoidOver Y} {X' : K.GroupoidOver Y'}

/-- A map over `R_k` *keeps weights and degrees*. -/
structure Keeps (F : MapOver K X X') : Prop where
  weight (y : Y) : X'.weight (F.functor.obj y) = X.weight y
  degree (y : Y) : X'.degree (F.functor.obj y) = X.degree y

end MapOver

namespace GroupoidOver

variable {K} {Y : Type u} [Groupoid.{v} Y] {Y' : Type u'} [Groupoid.{v'} Y']
  {X : K.GroupoidOver Y} {X' : K.GroupoidOver Y'}

/-- A functor that keeps weights and degrees, with each `C_y` isomorphic in `R_k` to `C'_{G y}`,
keeps the valued groupoids. -/
theorem keeps_toValued (G : Y ⥤ Y') (hw : ∀ y, X'.weight (G.obj y) = X.weight y)
    (hn : ∀ y, X'.degree (G.obj y) = X.degree y)
    (hp : ∀ y, Nonempty (X.proj.obj y ⟶ X'.proj.obj (G.obj y))) :
    ValuedGroupoid.Keeps X.toValued X'.toValued G :=
  ⟨hw, hn, fun y => K.classOf_eq_classOf_iff.2 (K.nonempty_hom_iff.1 (hp y))⟩

/-- Lemma 4.6(4) with its hypotheses weakened: a fully faithful, essentially surjective functor
that keeps weights and degrees, with each `C_y` isomorphic in `R_k` to `C'_{G y}` (no naturality
asked), keeps finiteness in each degree. -/
theorem finiteInEachDegree_iff (G : Y ⥤ Y') (hG : G.FullyFaithful) [G.EssSurj]
    (hn : ∀ y, X'.degree (G.obj y) = X.degree y) :
    X'.FiniteInEachDegree ↔ X.FiniteInEachDegree :=
  ValuedGroupoid.finiteInEachDegree_iff (X := X.toValued) (X' := X'.toValued) hn hG

variable [Infinite Pos]

/-- Lemma 4.6(4) with its hypotheses weakened: a fully faithful, essentially surjective functor
that keeps weights and degrees, with each `C_y` isomorphic in `R_k` to `C'_{G y}` (no naturality
asked), keeps the series. -/
theorem series_eq_of_fullyFaithful (G : Y ⥤ Y') (hG : G.FullyFaithful) [G.EssSurj]
    (hw : ∀ y, X'.weight (G.obj y) = X.weight y) (hn : ∀ y, X'.degree (G.obj y) = X.degree y)
    (hp : ∀ y, Nonempty (X.proj.obj y ⟶ X'.proj.obj (G.obj y))) :
    X'.series = X.series :=
  ValuedGroupoid.series_eq_of_fullyFaithful (keeps_toValued G hw hn hp) hG

/-- **Lemma 4.6(4)**, *Equivalences* (Paper II (Algebra) at main 1bc4e5e9, ALG-032): two groupoids
over `R_k` that are equivalent over `R_k` by an equivalence that keeps weights and degrees have the
same series. Neither needs to be finite in each degree (`finiteInEachDegree_iff`); without that,
the series are read with Mathlib's conventions (a `finsum` over an infinite support is `0`, and
`Nat.card` of an infinite automorphism group is `0`), so the equality gives no convergence. -/
theorem series_eq_of_equivalence (F : MapOver K X X') [F.functor.IsEquivalence] (h : F.Keeps) :
    X'.series = X.series :=
  series_eq_of_fullyFaithful F.functor (Functor.FullyFaithful.ofFullyFaithful F.functor) h.weight
    h.degree fun y => ⟨F.iso.hom.app y⟩

end GroupoidOver

/-! ## Families -/

namespace GroupoidOver

variable {K} {Y : Type u} [Groupoid.{v} Y] (X : K.GroupoidOver Y)

/-- **Lemma 4.6(1)**, *Copies*, finiteness (Paper II (Algebra) at main 1bc4e5e9, ALG-032): for a
groupoid over `R_k` with degrees at least `1`, finite in each degree, the groupoid of its families
is finite in each degree. -/
theorem FiniteInEachDegree.families [Infinite Pos] (hn : ∀ y, 1 ≤ X.degree y)
    (hX : X.FiniteInEachDegree) :
    X.toValued.families.FiniteInEachDegree :=
  ValuedGroupoid.FiniteInEachDegree.families X.toValued hn hX

/-- **Lemma 4.6(1)**, *Copies* (Paper II (Algebra) at main 1bc4e5e9, ALG-032): for a groupoid `X`
over `R_k` with finite hom-sets and degrees at least `1`, finite in each degree, over a field of
characteristic `0`, `μ(Fam(X)) = e^{μ(X)}`. The families are those of `FiniteFamily`, indexed by
`Fin m`, with the product of the classes `[C_{x_i}]` of their members as values, the class of
the product configuration. -/
theorem seriesExp_series [Infinite Pos] [CharZero k] [∀ y y' : Y, Finite (y ⟶ y')]
    (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    seriesExp X.series = X.toValued.families.series :=
  X.toValued.seriesExp_series hn hX

end GroupoidOver

end LinearContractionSystem

end Contraction
