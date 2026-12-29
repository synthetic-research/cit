import TranscendentalSyntaxMathlib.Algebra.ContextCardinals
import TranscendentalSyntaxMathlib.Algebra.OneIndexPresentations
import TranscendentalSyntaxMathlib.Algebra.Residuals
import TranscendentalSyntaxMathlib.ContractionSystems.Realisation

/-!
# Groupoids that separate selections

Paper I (Structure) at main 63647c06, Sections 4.3 and 4.4, for contraction systems: Proposition
4.20(4) (*Comparing selections*, `staging:prop:compare`, STR-402) but the last clause of its second
sentence, and (ii) of Theorem 4.24 (*The staging theorem*, `thm:staging`, STR-066) as printed on
main but the last clause of its last sentence, with the proofs of the paper, but a shorter one for
the first sentence of (4), which needs neither the count of instances and links nor connectedness.
Realisation provides groupoids with one object on which selections that differ on `L` execute
differently.

* `pointOver E`: the presentation of one index over `E` with the trivial group, of weight and
  degree `1` (`GroupoidOver.Bundled.oneIndex`): one object, with only its identity
  (`pointOver.star`, `pointOver_unique`, `pointOver_subsingleton_hom`, `overTypes_pointOver`).
* **The first sentence of (4).** If every position of every object of `X` has a required type,
  every position of every object of `Int_σ(X)` is linked, by completeness, so no configuration
  with a position is a residual of `Int_σ(X)` (`isEmpty_unmatched_of_required`,
  `notMem_residuals_int_of_required`). The one instance with no link is an object as soon as no
  type of it is required (`mem_residuals_int_of_notMem`, with `loneExecutionOfNotRequired`). So a
  configuration `E` on one position `r₀` is a residual of `Int_σ` of the point over `E` exactly
  when `σ` does not require the type of `r₀` (`mem_residuals_int_pointOver_iff`). A map over `R_k`
  carries residuals to residuals, and an essentially surjective one keeps them
  (`GroupoidOver.residuals_subset`, `GroupoidOver.residuals_eq_of_essImage`): if `σ` does not
  require that type and `σ'` does, no map over `R_k` goes from `Int_σ` to `Int_{σ'}` of the point
  at all (`isEmpty_mapOver_int_pointOver`), and the first sentence of (4) follows
  (`exists_mem_required_ne`, `exists_not_isEquivalence_of_required_ne`).
* **The second sentence of (4) but its last clause.** At the point over a configuration `C` on two
  positions `r` and `q` that form a pair, with `C/{{r, q}} = E₀` defined: the one instance with
  its pair linked and the mark `m` lies over `E₀`, has degree `1` and gives its link the mark `m`
  (`nonempty_hom_pairExecution`, `degree_pairExecution`, `c_pairExecution_of_mem`); two of them
  are isomorphic only if their marks agree (`eq_of_hom_pairExecution`); and every object of
  degree `1` over `E₀` is isomorphic to one of them (`exists_hom_pairExecution_of_degree`): it has
  one instance, and every position linked, as `E₀` has none. So there are as many classes of
  degree `1` over `E₀` as marks of the pair (`natCard_classesOver_int_pointOver`). An equivalence
  over `R_k` that keeps degrees is a bijection between the classes of degree `1` over `E₀` on its
  two sides (`GroupoidOver.classesOverEquiv`, the paper's "an equivalence over `R_k` would induce
  a bijection between these classes"), so none relates two executions that give the pair
  different numbers of marks (`exists_not_keepsDegrees_of_marks_ne`).
* **(ii) of the theorem but the last clause of its last sentence.** Expand is an equivalence over
  `R_k` that keeps degrees from the two stages to `Int_σ(X)` for the composite `σ`, so the two
  invariants above pass between them. If (a) fails, the composite and the direct execution
  require different types of `L` (`required_inter_ne_of_not_stagingConditionA`); if (b) fails at
  two types, the composite gives their pair two marks and the direct execution one
  (`marks_of_not_coveringOn`). Hence the two sentences
  (`exists_not_isEquivalence_of_not_stagingConditionA`,
  `exists_not_keepsDegrees_of_not_coveringOn`).

Lean reads the paper's text as follows.
* "A groupoid `X` over `R_k^L` with one object and one morphism" is a groupoid over `R_k` whose
  types lie in `L` (`OverTypes`), with a unique object and at most one morphism between two
  objects; "with its object of degree `1`" asks the degree `1` of every object.
* "An object over `E`" is an object `e` with `E ≅ p(e)`. "One execution has one class over `E'`
  and the other none" is read through the residuals (`GroupoidOver.residuals`): `E'` is a residual
  of one execution, that is, it has a class over `E'`, and not of the other. That this class is
  the only one is not shown; the conclusion does not need it. "The classes of degree `1` over
  `E₀`" are `GroupoidOver.classesOver 1 E₀`.
* "No equivalence over `R_k` relates `Y` and `Y'`" is read in both directions: no map over `R_k`
  from `Y` to `Y'` whose functor is an equivalence, and none from `Y'` to `Y`. "Keeps degrees"
  asks only the degrees, `n(G y) = n(y)`, not the weights.
* "`σ` and `σ'` require different types of `L`" is `σ.required ∩ L ≠ σ'.required ∩ L`, and "the
  numbers of marks `k ≠ k'`" of two complementary types `a, b ∈ L` are `σ.marks s(a, b)` and
  `σ'.marks s(a, b)`.
* "If (b) fails" is `¬ CoveringOn L (A ∩ B) R₁`: two complementary types of `L` on `A ∩ B` with no
  end in `R₁`.

By hand remain the last clause of the second sentence of (4) ("and none exists at all if
`min(k, k') ≤ 1` and neither type is complementary to itself") and the last clause of the last
sentence of (ii) ("and none exists at all if neither of the two types at which (b) fails is
complementary to itself, as in stellar resolution").

The package declarations used are `Selection` with its fields `marks` and `required`, and
`IsFree` (`TranscendentalSyntaxMathlib/Algebra/Selections.lean`); `MapOver` with its field
`functor`, `GroupoidOver.Bundled` with its fields `Obj` and `over`, and the fields `proj` and
`degree` of a groupoid over a groupoid and its `degree_eq_of_hom`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); `isoClass`, `isoClass_eq_iff`,
`isoClass_out` and `nonempty_hom_out` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`);
`GroupoidOver.classesOver` (`TranscendentalSyntaxMathlib/Algebra/Characters.lean`);
`GroupoidOver.classesOverEquiv` (`TranscendentalSyntaxMathlib/Algebra/ContextCardinals.lean`);
`OneIndex`, `OneIndex.star` and `GroupoidOver.Bundled.oneIndex`
(`TranscendentalSyntaxMathlib/Algebra/OneIndexPresentations.lean`); `GroupoidOver.residuals`,
`GroupoidOver.residuals_subset` and `GroupoidOver.residuals_eq_of_essImage`
(`TranscendentalSyntaxMathlib/Algebra/Residuals.lean`); `IndexedFamily` with its fields `Index`
and `member`, and `IndexedFamily.Hom.mk`
(`TranscendentalSyntaxMathlib/Algebra/IndexedFamilies.lean`); `ContractionSystem` with its fields
`Compl`, `typ` and `contract`, `Configurations` with its fields `S` and `C`, `isoMk`, `Unmatched`,
`Unmatched.emptyEquiv`, `Unmatched.mapEquiv`, `sym2Equiv`, `IsPair`, `Natural`, `TypesKept`,
`Local`, `Staged`, `ContractionSystem.GroupoidOver` and `ContractionSystem.MapOver`
(`TranscendentalSyntaxMathlib/ContractionSystems/PartialSystems.lean`);
`Marked` with its fields `y`, `N`, `c`, `isMatching`, `complete`, `one_le`, `le_marks` and
`eq_zero`, `Marked.Hom` with its fields `base`, `map_N` and `map_c`, and `pairTypes`
(`TranscendentalSyntaxMathlib/ContractionSystems/MarkedMatchings.lean`); `typ_prod`, `Family`,
`fam`, `Execution` with its field `toMarked`, and `int`
(`TranscendentalSyntaxMathlib/ContractionSystems/Families.lean`); `typesOn`, `pairSym_mk_of_compl`,
`symbolSelection`, `loneFamily`, `loneEquiv`, `transport_loneEquiv` and
`loneExecutionOfNotRequired` (`TranscendentalSyntaxMathlib/ContractionSystems/Multiplicities.lean`);
`expand` and `expand_keeps`, with the instances that make `expand` an equivalence
(`TranscendentalSyntaxMathlib/ContractionSystems/TwoStages.lean`); `Selection.support_required`,
`AgreeOn`, `OverTypes`, `TypesIn` and `pairTypes_fam`
(`TranscendentalSyntaxMathlib/ContractionSystems/ComparingSelections.lean`); `CoveringOn`,
`StagingConditionA`, `symbolSelection_mul_marks_of_compl`, `support_symbolSelection_mul` and
`agreeOn_stagedRequired_iff` (`TranscendentalSyntaxMathlib/ContractionSystems/StagingTheorem.lean`);
and `RealisedZeroOn`, `RealisedOn`, `toLoneFamily` and `pairExecution`
(`TranscendentalSyntaxMathlib/ContractionSystems/Realisation.lean`). No core declaration is used.
-/

open CategoryTheory

universe u v w w' x x'

namespace Contraction

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v} {K : ContractionSystem Sym Ty Conf}

/-! ## The point over a configuration -/

section Point

variable (K) in
/-- **The point over a configuration** `E` (Paper I, the proof of Proposition 4.20(4)): the
presentation of one index over `E` with the trivial group, of weight and degree `1`, a groupoid
with one object and only its identity. -/
def pointOver (E : K.Configurations) : GroupoidOver.{u, v, w, w', x, x'} K :=
  GroupoidOver.Bundled.oneIndex E (1 : PUnit.{x' + 1} →* Aut E) 1 1

/-- The object of the point over a configuration. -/
def pointOver.star (E : K.Configurations) : (pointOver.{u, v, w, w', x, x'} K E).Obj :=
  OneIndex.star PUnit.{x' + 1}

/-- The point has one object. -/
theorem pointOver_unique (E : K.Configurations) :
    Nonempty (Unique (pointOver.{u, v, w, w', x, x'} K E).Obj) :=
  ⟨inferInstanceAs (Unique (OneIndex.{x} PUnit.{x' + 1}))⟩

/-- The point has at most one morphism between two objects. -/
theorem pointOver_subsingleton_hom (E : K.Configurations)
    (z z' : (pointOver.{u, v, w, w', x, x'} K E).Obj) : Subsingleton (z ⟶ z') :=
  inferInstanceAs (Subsingleton PUnit.{x' + 1})

/-- The point over a configuration whose types lie in `L` lies over `R_k^L`. -/
theorem overTypes_pointOver {L : Set Ty} {E : K.Configurations} (h : K.TypesIn L E) :
    OverTypes L (pointOver.{u, v, w, w', x, x'} K E) :=
  fun _ r => h r

end Point

/-! ## Required types: the first sentence of Proposition 4.20(4) -/

section Required

variable (h2 : K.Natural)
  (h0 : ∀ ⦃S : Type u⦄ [Finite S] (C : Conf S),
    K.contract C ∅ = some (K.transport (Unmatched.emptyEquiv S) C))
  {σ : Selection ℕ Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- If every position of every object of `X` has a required type, every position of every object
of `Int_σ(X)` is linked: completeness. -/
theorem isEmpty_unmatched_of_required
    (hX : ∀ (z : X.Obj) (r : (X.over.proj.obj z).S), K.typ (X.over.proj.obj z).C r ∈ σ.required)
    (e : (int h2 σ X).Obj) : IsEmpty (Unmatched e.toMarked.N) :=
  ⟨fun ⟨p, hp⟩ => by
    obtain ⟨t, ht, hpt⟩ := e.toMarked.complete p (by
      show K.typ (K.prod _ _) p ∈ σ.required
      rw [K.typ_prod]
      exact hX _ _)
    exact hp t ht hpt⟩

/-- If every position of every object of `X` has a required type, no configuration with a position
is a residual of `Int_σ(X)`. -/
theorem notMem_residuals_int_of_required
    (hX : ∀ (z : X.Obj) (r : (X.over.proj.obj z).S), K.typ (X.over.proj.obj z).C r ∈ σ.required)
    {E : K.Configurations} (r : E.S) : E ∉ (int h2 σ X).over.residuals :=
  fun ⟨e, ⟨f⟩⟩ => (isEmpty_unmatched_of_required h2 hX e).false (f.toEquiv r)

include h0 in
/-- The one instance of `y` with no link, an object of `Int_σ(X)` as soon as no type of `C_y` is
required, lies over `C_y`, by the bijection `r ↦ (1, r)`: `C_y` is a residual of `Int_σ(X)`. -/
theorem mem_residuals_int_of_notMem (y : X.Obj)
    (hy : ∀ r, K.typ (X.over.proj.obj y).C r ∉ σ.required) :
    X.over.proj.obj y ∈ (int h2 σ X).over.residuals :=
  ⟨loneExecutionOfNotRequired h2 h0 y hy, ⟨(isoMk (loneEquiv y) (transport_loneEquiv y)).hom⟩⟩

include h0 in
/-- **The point over a configuration on one position** `r₀` (Paper I, the proof of Proposition
4.20(4)): that configuration is a residual of `Int_σ` of the point exactly when `σ` does not
require the type of `r₀`; the one instance with no link lies over it if `σ` does not, and no
object does if `σ` does, as completeness links every position. -/
theorem mem_residuals_int_pointOver_iff {E : K.Configurations} {r₀ : E.S} (hr₀ : ∀ r, r = r₀) :
    E ∈ (int h2 σ (pointOver.{u, v, w, w', x, x'} K E)).over.residuals ↔
      K.typ E.C r₀ ∉ σ.required :=
  ⟨fun h hreq => notMem_residuals_int_of_required h2 (fun _ r => by rw [hr₀ r]; exact hreq) r₀ h,
    fun h => mem_residuals_int_of_notMem h2 h0 (pointOver.star E) fun r => by
      rw [hr₀ r]; exact h⟩

include h0 in
/-- **The stronger form, one way** (Paper I, the proof of Proposition 4.20(4)): if `σ` does not
require the type of the one position of `E` and `σ'` does, no map over `R_k` goes from `Int_σ` to
`Int_{σ'}` of the point over `E`. -/
theorem isEmpty_mapOver_int_pointOver {E : K.Configurations} {r₀ : E.S} (hr₀ : ∀ r, r = r₀)
    {σ' : Selection ℕ Ty} (hσ : K.typ E.C r₀ ∉ σ.required) (hσ' : K.typ E.C r₀ ∈ σ'.required) :
    IsEmpty (MapOver (int h2 σ (pointOver.{u, v, w, w', x, x'} K E)) (int h2 σ' (pointOver K E))) :=
  ⟨fun F => (mem_residuals_int_pointOver_iff h2 h0 hr₀).1
    (GroupoidOver.residuals_subset F ((mem_residuals_int_pointOver_iff h2 h0 hr₀).2 hσ)) hσ'⟩

/-- A type of `L` that two selections requiring different types of `L` do not both require. -/
theorem exists_mem_required_ne {L : Set Ty} {σ' : Selection ℕ Ty}
    (h : σ.required ∩ L ≠ σ'.required ∩ L) :
    ∃ a ∈ L, ¬ (a ∈ σ.required ↔ a ∈ σ'.required) := by
  by_contra hc
  push Not at hc
  exact h (Set.ext fun b => ⟨fun hb => ⟨(hc b hb.2).1 hb.1, hb.2⟩,
    fun hb => ⟨(hc b hb.2).2 hb.1, hb.2⟩⟩)

include h0 in
/-- **Proposition 4.20(4)**, its first sentence (Paper I, `staging:prop:compare`, STR-402): if the
system satisfies (C2), `C/∅ = C` and (R0_L), and `σ` and `σ'` require different types of `L`,
there is a groupoid `X` over `R_k^L` with one object and one morphism for which no equivalence over
`R_k` relates `Int_σ(X)` and `Int_{σ'}(X)`: the point over a configuration on one position, of a
type of `L` that one requires and the other does not. -/
theorem exists_not_isEquivalence_of_required_ne {L : Set Ty} (hR : K.RealisedZeroOn L)
    {σ' : Selection ℕ Ty} (h : σ.required ∩ L ≠ σ'.required ∩ L) :
    ∃ X : GroupoidOver.{u, v, w, w', x, x'} K, OverTypes L X ∧ Nonempty (Unique X.Obj) ∧
      (∀ z z' : X.Obj, Subsingleton (z ⟶ z')) ∧
      (∀ F : MapOver (int h2 σ X) (int h2 σ' X), ¬ F.functor.IsEquivalence) ∧
      ∀ F : MapOver (int h2 σ' X) (int h2 σ X), ¬ F.functor.IsEquivalence := by
  obtain ⟨a, ha, hne⟩ := exists_mem_required_ne h
  obtain ⟨E, r₀, hr₀, hty⟩ := hR.1 a ha
  have hiff : ∀ τ : Selection ℕ Ty,
      E ∈ (int h2 τ (pointOver.{u, v, w, w', x, x'} K E)).over.residuals ↔ a ∉ τ.required :=
    fun τ => by rw [mem_residuals_int_pointOver_iff h2 h0 hr₀, hty]
  refine ⟨pointOver K E, overTypes_pointOver fun r => by rw [hr₀ r, hty]; exact ha,
    pointOver_unique E, pointOver_subsingleton_hom E, fun F hF => ?_, fun F hF => ?_⟩
  · exact hne (not_iff_not.1 ((hiff σ).symm.trans ((Set.ext_iff.1
      (GroupoidOver.residuals_eq_of_essImage F (Functor.EssSurj.mem_essImage F.functor)) E).trans
        (hiff σ'))))
  · exact hne (not_iff_not.1 ((hiff σ).symm.trans ((Set.ext_iff.1
      (GroupoidOver.residuals_eq_of_essImage F (Functor.EssSurj.mem_essImage F.functor))
        E).symm.trans (hiff σ'))))

end Required

/-! ## Marks: the second sentence of Proposition 4.20(4) -/

section Marks

variable (h2 : K.Natural) {σ : Selection ℕ Ty}

section Pair

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} (y : X.Obj) {r q : (X.over.proj.obj y).S}
  (hp : K.IsPair (X.over.proj.obj y).C s(r, q)) (hrq : ∀ r', r' = r ∨ r' = q)
  {D : Conf (Unmatched ({s(r, q)} : Finset (Sym2 (X.over.proj.obj y).S)))}
  (hD : K.contract (X.over.proj.obj y).C {s(r, q)} = some D)

/-- The one instance of `y` with its pair linked lies over `C_y/{{r, q}}`. -/
theorem nonempty_hom_pairExecution {m : ℕ} (hm : 1 ≤ m)
    (hσ : m ≤ σ.marks (K.pairTypes (X.over.proj.obj y).C s(r, q))) :
    Nonempty ((⟨Unmatched ({s(r, q)} : Finset (Sym2 (X.over.proj.obj y).S)), D⟩ :
      K.Configurations) ⟶ (int h2 σ X).over.proj.obj (pairExecution h2 y hp hrq hD hm hσ)) :=
  ⟨(isoMk (Unmatched.mapEquiv (toLoneFamily y).toEquiv {s(r, q)}) rfl).hom⟩

/-- The one instance of `y` with its pair linked has the degree of `y`. -/
theorem degree_pairExecution {m : ℕ} (hm : 1 ≤ m)
    (hσ : m ≤ σ.marks (K.pairTypes (X.over.proj.obj y).C s(r, q))) :
    (int h2 σ X).over.degree (pairExecution h2 y hp hrq hD hm hσ) = X.over.degree y :=
  Fintype.sum_unique fun _ : PUnit => X.over.degree y

/-- The one instance of `y` with its pair linked gives its link the mark `m`. -/
theorem c_pairExecution_of_mem {m : ℕ} (hm : 1 ≤ m)
    (hσ : m ≤ σ.marks (K.pairTypes (X.over.proj.obj y).C s(r, q))) {t}
    (ht : t ∈ (pairExecution h2 y hp hrq hD hm hσ).toMarked.N) :
    (pairExecution h2 y hp hrq hD hm hσ).toMarked.c t = m := by
  show Set.indicator _ (fun _ => m) t = m
  exact Set.indicator_of_mem (Finset.mem_coe.2 ht) _

/-- Two executions of one instance of `y` with its pair linked are isomorphic only if their marks
agree: morphisms keep marks. -/
theorem eq_of_hom_pairExecution {m m' : ℕ} {hm : 1 ≤ m}
    {hσ : m ≤ σ.marks (K.pairTypes (X.over.proj.obj y).C s(r, q))} {hm' : 1 ≤ m'}
    {hσ' : m' ≤ σ.marks (K.pairTypes (X.over.proj.obj y).C s(r, q))}
    (f : pairExecution h2 y hp hrq hD hm hσ ⟶ pairExecution h2 y hp hrq hD hm' hσ') :
    m = m' := by
  have ht : Sym2.map (toLoneFamily y).toEquiv s(r, q) ∈
      (pairExecution h2 y hp hrq hD hm hσ).toMarked.N :=
    Finset.mem_map_of_mem _ (Finset.mem_singleton_self _)
  have ht' : Sym2.map ((fam X).over.proj.map (Marked.Hom.base f)).toEquiv
      (Sym2.map (toLoneFamily y).toEquiv s(r, q)) ∈
        (pairExecution h2 y hp hrq hD hm' hσ').toMarked.N := by
    rw [← Marked.Hom.map_N f]
    exact Finset.mem_map_of_mem _ ht
  exact (c_pairExecution_of_mem h2 y hp hrq hD hm hσ ht).symm.trans
    ((Marked.Hom.map_c f _).symm.trans (c_pairExecution_of_mem h2 y hp hrq hD hm' hσ' ht'))

end Pair

section PointPair

variable {C : K.Configurations} {r q : C.S} (hp : K.IsPair C.C s(r, q))
  (hrq : ∀ r', r' = r ∨ r' = q) {D : Conf (Unmatched ({s(r, q)} : Finset (Sym2 C.S)))}
  (hD : K.contract C.C {s(r, q)} = some D)

/-- **An object of degree `1` over `C/{{r, q}}`** at the point over a configuration `C` on two
positions `r` and `q` that form a pair (Paper I, the proof of Proposition 4.20(4)) is, up to
isomorphism, the one instance with its pair linked, with a mark between `1` and the marks of the
pair: it has one instance, as the degree counts the instances, and every position linked, as
`C/{{r, q}}` has no position, so its matching is the pair. -/
theorem exists_hom_pairExecution_of_degree (e : (int h2 σ (pointOver.{u, v, w, w', x, x'} K C)).Obj)
    (hd : (int h2 σ (pointOver K C)).over.degree e = 1)
    (he : Nonempty ((⟨Unmatched ({s(r, q)} : Finset (Sym2 C.S)), D⟩ : K.Configurations) ⟶
      (int h2 σ (pointOver K C)).over.proj.obj e)) :
    ∃ (m : ℕ) (hm : 1 ≤ m) (hσ : m ≤ σ.marks (K.pairTypes C.C s(r, q))),
      Nonempty (pairExecution h2 (pointOver.star C) hp hrq hD hm hσ ⟶ e) := by
  classical
  obtain ⟨f⟩ := he
  have hcard : Fintype.card e.toMarked.y.Index = 1 :=
    (Finset.card_eq_sum_ones _).trans hd
  obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.1 hcard
  have hpos : ∀ p : e.toMarked.y.Pos, p = ⟨v₀, r⟩ ∨ p = ⟨v₀, q⟩ := by
    rintro ⟨v, s⟩
    obtain rfl := hv₀ v
    rcases hrq s with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hlinked : ∀ p : e.toMarked.y.Pos, ∃ t ∈ e.toMarked.N, p ∈ t := by
    intro p
    by_contra hn
    push Not at hn
    obtain ⟨r', hr'⟩ := f.toEquiv.symm ⟨p, hn⟩
    rcases hrq r' with rfl | rfl
    · exact hr' _ (Finset.mem_singleton_self _) (Sym2.mem_mk_left _ _)
    · exact hr' _ (Finset.mem_singleton_self _) (Sym2.mem_mk_right _ _)
  have hpair : ∀ t ∈ e.toMarked.N, t = s(⟨v₀, r⟩, ⟨v₀, q⟩) := by
    intro t ht
    obtain ⟨p₁, p₂, hne, rfl, -⟩ := e.toMarked.isMatching.1 t ht
    rcases hpos p₁ with rfl | rfl <;> rcases hpos p₂ with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne
  have hN : e.toMarked.N = {s(⟨v₀, r⟩, ⟨v₀, q⟩)} := by
    obtain ⟨t, ht, -⟩ := hlinked ⟨v₀, r⟩
    exact Finset.eq_singleton_iff_unique_mem.2 ⟨hpair t ht ▸ ht, hpair⟩
  have hmem : s(⟨v₀, r⟩, ⟨v₀, q⟩) ∈ e.toMarked.N := by
    rw [hN]
    exact Finset.mem_singleton_self _
  have hm := e.toMarked.one_le _ hmem
  have hσ : e.toMarked.c s(⟨v₀, r⟩, ⟨v₀, q⟩) ≤ σ.marks (K.pairTypes C.C s(r, q)) :=
    (e.toMarked.le_marks _ hmem).trans_eq (congrArg σ.marks (pairTypes_fam _ _ _))
  let perm : PUnit.{u + 1} ≃ e.toMarked.y.Index :=
    ⟨fun _ => v₀, fun _ => PUnit.unit, fun _ => rfl, fun v => (hv₀ v).symm⟩
  let base : (loneFamily (pointOver.star.{u, v, w, w', x, x'} C) : Family _) ⟶
      e.toMarked.y :=
    IndexedFamily.Hom.mk perm fun _ => 𝟙 _
  have hmapN : (pairExecution h2 (pointOver.star C) hp hrq hD hm hσ).toMarked.N.map
      (sym2Equiv ((fam (pointOver K C)).over.proj.map base).toEquiv).toEmbedding =
        e.toMarked.N := by
    rw [hN]
    rfl
  refine ⟨_, hm, hσ, ⟨(⟨base, hmapN, fun t => ?_⟩ :
    Marked.Hom (pairExecution h2 (pointOver.star C) hp hrq hD hm hσ).toMarked
      e.toMarked)⟩⟩
  have hiff : Sym2.map ((fam (pointOver K C)).over.proj.map base).toEquiv t ∈ e.toMarked.N ↔
      t ∈ (pairExecution h2 (pointOver.star C) hp hrq hD hm hσ).toMarked.N := by
    rw [← hmapN]
    exact Finset.mem_map' _
  by_cases ht : t ∈ (pairExecution h2 (pointOver.star C) hp hrq hD hm hσ).toMarked.N
  · exact (congrArg e.toMarked.c (hpair _ (hiff.2 ht))).trans
      (c_pairExecution_of_mem h2 (pointOver.star C) hp hrq hD hm hσ ht).symm
  · exact (e.toMarked.eq_zero _ fun h => ht (hiff.1 h)).trans
      ((pairExecution h2 (pointOver.star C) hp hrq hD hm hσ).toMarked.eq_zero t ht).symm

include hp hrq hD in
/-- **The classes of degree `1` over `C/{{r, q}}`** at the point over a configuration `C` on two
positions `r` and `q` that form a pair (Paper I, the proof of Proposition 4.20(4)): there are as
many as the marks that `σ` gives the pair, one for each mark. -/
theorem natCard_classesOver_int_pointOver :
    Nat.card ((int h2 σ (pointOver.{u, v, w, w', x, x'} K C)).over.classesOver 1
      (⟨Unmatched ({s(r, q)} : Finset (Sym2 C.S)), D⟩ : K.Configurations)) =
      σ.marks (K.pairTypes C.C s(r, q)) := by
  let std : Fin (σ.marks (K.pairTypes C.C s(r, q))) →
      (int h2 σ (pointOver.{u, v, w, w', x, x'} K C)).Obj := fun i =>
    pairExecution h2 (pointOver.star C) hp hrq hD (m := i.1 + 1) (Nat.le_add_left 1 i.1)
      (Nat.succ_le_of_lt i.2)
  let φ : Fin (σ.marks (K.pairTypes C.C s(r, q))) →
      (int h2 σ (pointOver.{u, v, w, w', x, x'} K C)).over.classesOver 1
        (⟨Unmatched ({s(r, q)} : Finset (Sym2 C.S)), D⟩ : K.Configurations) := fun i =>
    ⟨isoClass (std i), by
      obtain ⟨g⟩ := nonempty_hom_out (std i)
      obtain ⟨f⟩ := nonempty_hom_pairExecution h2 (pointOver.star C) hp hrq hD
        (m := i.1 + 1) (Nat.le_add_left 1 i.1) (Nat.succ_le_of_lt i.2)
      exact ⟨((int h2 σ (pointOver K C)).over.degree_eq_of_hom g).symm.trans
          (degree_pairExecution h2 (pointOver.star C) hp hrq hD _ _),
        ⟨f ≫ (int h2 σ (pointOver K C)).over.proj.map (Groupoid.inv g)⟩⟩⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun i j hij => ?_, fun κ => ?_⟩
    · obtain ⟨g⟩ := isoClass_eq_iff.1 (congrArg Subtype.val hij)
      have := eq_of_hom_pairExecution h2 (pointOver.star C) hp hrq hD g
      exact Fin.ext (by omega)
    · obtain ⟨m, hm, hσ, ⟨g⟩⟩ :=
        exists_hom_pairExecution_of_degree h2 hp hrq hD κ.1.out κ.2.1 κ.2.2
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      exact ⟨⟨n, by omega⟩, Subtype.ext ((isoClass_eq_iff.2 ⟨g⟩).trans (isoClass_out κ.1))⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_eq_fintype_card, Fintype.card_fin]

end PointPair

/-- **Proposition 4.20(4)**, its second sentence but its last clause (Paper I,
`staging:prop:compare`, STR-402): if the system satisfies (C2) and (R_L), and `σ` and `σ'` give
two complementary types `a, b ∈ L` the numbers of marks `k ≠ k'`, there is a groupoid `X` over
`R_k^L` with one object and one morphism, and its object of degree `1`, for which no equivalence
over `R_k` that keeps degrees relates `Int_σ(X)` and `Int_{σ'}(X)`: the point over a
configuration `C` on two positions, of types `a` and `b`, that contracts along its pair to `E₀`;
the two executions have `k` and `k'` classes of degree `1` over `E₀`. -/
theorem exists_not_keepsDegrees_of_marks_ne {L : Set Ty} (hR : K.RealisedOn L)
    {σ' : Selection ℕ Ty} {a b : Ty} (ha : a ∈ L) (hb : b ∈ L) (hab : K.Compl a b)
    (hk : σ.marks s(a, b) ≠ σ'.marks s(a, b)) :
    ∃ X : GroupoidOver.{u, v, w, w', x, x'} K, OverTypes L X ∧ Nonempty (Unique X.Obj) ∧
      (∀ z z' : X.Obj, Subsingleton (z ⟶ z')) ∧ (∀ z, X.over.degree z = 1) ∧
      (∀ F : MapOver (int h2 σ X) (int h2 σ' X), F.functor.IsEquivalence →
        ¬ ∀ e, (int h2 σ' X).over.degree (F.functor.obj e) = (int h2 σ X).over.degree e) ∧
      ∀ F : MapOver (int h2 σ' X) (int h2 σ X), F.functor.IsEquivalence →
        ¬ ∀ e, (int h2 σ X).over.degree (F.functor.obj e) = (int h2 σ' X).over.degree e := by
  obtain ⟨C, r, q, hne, hrq, hr, hq, D, hD⟩ := hR.2 a ha b hb hab
  have hp : K.IsPair C.C s(r, q) := ⟨r, q, hne, rfl, by rw [hr, hq]; exact hab⟩
  have htypes : K.pairTypes C.C s(r, q) = s(a, b) := by
    show s(K.typ C.C r, K.typ C.C q) = s(a, b)
    rw [hr, hq]
  have hcount : ∀ τ : Selection ℕ Ty,
      Nat.card ((int h2 τ (pointOver.{u, v, w, w', x, x'} K C)).over.classesOver 1
        (⟨Unmatched ({s(r, q)} : Finset (Sym2 C.S)), D⟩ : K.Configurations)) = τ.marks s(a, b) :=
    fun τ => (natCard_classesOver_int_pointOver h2 hp hrq hD).trans (congrArg τ.marks htypes)
  refine ⟨pointOver K C, overTypes_pointOver fun r' => ?_, pointOver_unique C,
    pointOver_subsingleton_hom C, fun _ => rfl, fun F hF hd => ?_, fun F hF hd => ?_⟩
  · rcases hrq r' with rfl | rfl
    · rw [hr]; exact ha
    · rw [hq]; exact hb
  · exact hk ((hcount σ).symm.trans ((Nat.card_congr
      (GroupoidOver.classesOverEquiv F hd 1 _)).trans (hcount σ')))
  · exact hk ((hcount σ).symm.trans ((Nat.card_congr
      (GroupoidOver.classesOverEquiv F hd 1 _)).symm.trans (hcount σ')))

end Marks

/-! ## Theorem 4.24(ii) -/

section Staging

variable (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged) {L R₁ R₂ : Set Ty}
  {A B : Set Sym}

/-- **If (a) fails** (Paper I, the proof of Theorem 4.24), the composite `(A, R₁) · (B, R₂)` of
the two stages and the direct execution `(A ∪ B, R₂)` require different types of `L`: they give
the same marks to the pairs of types of `L`, as the support of the composite does, and (a) says
exactly that the support agrees with the direct execution on `L`. -/
theorem required_inter_ne_of_not_stagingConditionA (h : ¬ K.StagingConditionA L R₁ R₂ A B) :
    (K.symbolSelection R₁ A * K.symbolSelection R₂ B).required ∩ L ≠
      (K.symbolSelection R₂ (A ∪ B)).required ∩ L := fun heq => by
  refine h (K.agreeOn_stagedRequired_iff.1 ⟨fun c hc => ?_, fun _ _ _ _ _ => rfl⟩)
  rw [← support_symbolSelection_mul, Selection.support_required]
  have := congrArg (c ∈ ·) heq
  simp only [Set.mem_inter_iff, hc, and_true, eq_iff_iff] at this
  exact this

/-- **If (b) fails** at complementary types `a, b` on `A ∩ B` with no end in `R₁` (Paper I, the
proof of Theorem 4.24), the composite of the two stages gives the pair two marks and the direct
execution one. -/
theorem marks_of_not_coveringOn {a b : Ty} (hab : K.Compl a b) (haAB : a ∈ K.typesOn (A ∩ B))
    (ha : a ∉ R₁) (hb : b ∉ R₁) :
    (K.symbolSelection R₁ A * K.symbolSelection R₂ B).marks s(a, b) = 2 ∧
      (K.symbolSelection R₂ (A ∪ B)).marks s(a, b) = 1 := by
  classical
  obtain ⟨f, ⟨hfA, hfB⟩, hf⟩ := haAB
  have hfree : IsFree (R₁ ∩ K.typesOn A) s(a, b) := by
    intro c hc hc'
    rcases Sym2.mem_iff.1 hc with rfl | rfl
    · exact ha hc'.1
    · exact hb hc'.1
  refine ⟨?_, ?_⟩
  · have := symbolSelection_mul_marks_of_compl K R₁ R₂ A B hab hf
    rw [ite_eq_left hfA, ite_eq_left hfree, ite_eq_left hfB] at this
    omega
  · simp only [symbolSelection, pairSym_mk_of_compl K hab, hf, Option.elim]
    exact ite_eq_left (Or.inl hfA)

include h1 h3 h4 in
/-- **Theorem 4.24(ii)** as printed on main, its sentence on (a) (Paper I, `thm:staging`,
STR-066): if (a) fails and the system satisfies (C1)–(C4) and (R0_L), there is a groupoid `X` over
`R_k^L` with one object and one morphism for which no equivalence over `R_k` relates the two stages
`Int_{(B, R₂)}(Int_{(A, R₁)}(X))` and the direct execution `Int_{(A ∪ B, R₂)}(X)`. Expand relates
the two stages and `Int_σ(X)` for the composite `σ`, which requires other types of `L` than the
direct execution; the point of Proposition 4.20(4) separates them. -/
theorem exists_not_isEquivalence_of_not_stagingConditionA (hR : K.RealisedZeroOn L)
    (ha : ¬ K.StagingConditionA L R₁ R₂ A B) :
    ∃ X : GroupoidOver.{u, v, w, w', x, x'} K, OverTypes L X ∧ Nonempty (Unique X.Obj) ∧
      (∀ z z' : X.Obj, Subsingleton (z ⟶ z')) ∧
      (∀ F : MapOver (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X))
        (int h2 (K.symbolSelection R₂ (A ∪ B)) X), ¬ F.functor.IsEquivalence) ∧
      ∀ F : MapOver (int h2 (K.symbolSelection R₂ (A ∪ B)) X)
        (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X)),
          ¬ F.functor.IsEquivalence := by
  obtain ⟨c, hc, hne⟩ := exists_mem_required_ne (required_inter_ne_of_not_stagingConditionA ha)
  obtain ⟨E, r₀, hr₀, hty⟩ := hR.1 c hc
  have hiff : ∀ τ : Selection ℕ Ty,
      E ∈ (int h2 τ (pointOver.{u, v, w, w', x, x'} K E)).over.residuals ↔ c ∉ τ.required :=
    fun τ => by rw [mem_residuals_int_pointOver_iff h2 h4.1 hr₀, hty]
  have hT := (Set.ext_iff.1 (GroupoidOver.residuals_eq_of_essImage (expand h1 h2 h3 h4
    (σ := K.symbolSelection R₁ A) (σ' := K.symbolSelection R₂ B)
      (X := pointOver.{u, v, w, w', x, x'} K E)) (Functor.EssSurj.mem_essImage _)) E).trans
        (hiff (K.symbolSelection R₁ A * K.symbolSelection R₂ B))
  refine ⟨pointOver K E, overTypes_pointOver fun r => by rw [hr₀ r, hty]; exact hc,
    pointOver_unique E, pointOver_subsingleton_hom E, fun F hF => ?_, fun F hF => ?_⟩
  · exact hne (not_iff_not.1 (hT.symm.trans ((Set.ext_iff.1
      (GroupoidOver.residuals_eq_of_essImage F (Functor.EssSurj.mem_essImage F.functor)) E).trans
        (hiff _))))
  · exact hne (not_iff_not.1 (hT.symm.trans ((Set.ext_iff.1
      (GroupoidOver.residuals_eq_of_essImage F (Functor.EssSurj.mem_essImage F.functor))
        E).symm.trans (hiff _))))

include h1 h3 h4 in
/-- **Theorem 4.24(ii)** as printed on main, its sentence on (b) but its last clause (Paper I,
`thm:staging`, STR-066): if (b) fails and the system satisfies (C1)–(C4) and (R_L), there is a
groupoid `X` over `R_k^L` with one object and one morphism, and its object of degree `1`, for which
no equivalence over `R_k` that keeps degrees relates the two stages
`Int_{(B, R₂)}(Int_{(A, R₁)}(X))` and the direct execution `Int_{(A ∪ B, R₂)}(X)`. Expand relates
the two stages and `Int_σ(X)` for the composite `σ`, keeping degrees, and the composite gives the
pair at which (b) fails two marks, the direct execution one. -/
theorem exists_not_keepsDegrees_of_not_coveringOn (hR : K.RealisedOn L)
    (hb : ¬ K.CoveringOn L (A ∩ B) R₁) :
    ∃ X : GroupoidOver.{u, v, w, w', x, x'} K, OverTypes L X ∧ Nonempty (Unique X.Obj) ∧
      (∀ z z' : X.Obj, Subsingleton (z ⟶ z')) ∧ (∀ z, X.over.degree z = 1) ∧
      (∀ F : MapOver (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X))
        (int h2 (K.symbolSelection R₂ (A ∪ B)) X), F.functor.IsEquivalence →
          ¬ ∀ e, (int h2 (K.symbolSelection R₂ (A ∪ B)) X).over.degree (F.functor.obj e) =
            (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X)).over.degree e) ∧
      ∀ F : MapOver (int h2 (K.symbolSelection R₂ (A ∪ B)) X)
        (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X)),
          F.functor.IsEquivalence →
            ¬ ∀ e, (int h2 (K.symbolSelection R₂ B)
              (int h2 (K.symbolSelection R₁ A) X)).over.degree (F.functor.obj e) =
                (int h2 (K.symbolSelection R₂ (A ∪ B)) X).over.degree e := by
  simp only [CoveringOn, not_forall, not_or] at hb
  obtain ⟨a, ha, b, hbL, hab, haAB, haR, hbR⟩ := hb
  obtain ⟨h2m, h1m⟩ := marks_of_not_coveringOn (R₂ := R₂) hab haAB haR hbR
  obtain ⟨C, r, q, hne, hrq, hr, hq, D, hD⟩ := hR.2 a ha b hbL hab
  have hp : K.IsPair C.C s(r, q) := ⟨r, q, hne, rfl, by rw [hr, hq]; exact hab⟩
  have htypes : K.pairTypes C.C s(r, q) = s(a, b) := by
    show s(K.typ C.C r, K.typ C.C q) = s(a, b)
    rw [hr, hq]
  have hcount : ∀ τ : Selection ℕ Ty,
      Nat.card ((int h2 τ (pointOver.{u, v, w, w', x, x'} K C)).over.classesOver 1
        (⟨Unmatched ({s(r, q)} : Finset (Sym2 C.S)), D⟩ : K.Configurations)) = τ.marks s(a, b) :=
    fun τ => (natCard_classesOver_int_pointOver h2 hp hrq hD).trans (congrArg τ.marks htypes)
  have hT := (Nat.card_congr (GroupoidOver.classesOverEquiv (expand h1 h2 h3 h4
    (σ := K.symbolSelection R₁ A) (σ' := K.symbolSelection R₂ B)
      (X := pointOver.{u, v, w, w', x, x'} K C)) (expand_keeps h1 h2 h3 h4).degree 1
        (⟨Unmatched ({s(r, q)} : Finset (Sym2 C.S)), D⟩ : K.Configurations))).trans
          ((hcount _).trans h2m)
  refine ⟨pointOver K C, overTypes_pointOver fun r' => ?_, pointOver_unique C,
    pointOver_subsingleton_hom C, fun _ => rfl, fun F hF hd => ?_, fun F hF hd => ?_⟩
  · rcases hrq r' with rfl | rfl
    · rw [hr]; exact ha
    · rw [hq]; exact hbL
  · have := ((Nat.card_congr (GroupoidOver.classesOverEquiv F hd 1 _)).symm.trans hT).symm.trans
      ((hcount _).trans h1m)
    omega
  · have := ((Nat.card_congr (GroupoidOver.classesOverEquiv F hd 1 _)).trans hT).symm.trans
      ((hcount _).trans h1m)
    omega

end Staging

end ContractionSystem

end Contraction
