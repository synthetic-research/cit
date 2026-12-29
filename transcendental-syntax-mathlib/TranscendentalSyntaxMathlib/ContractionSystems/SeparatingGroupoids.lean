import TranscendentalSyntaxMathlib.Algebra.AutomorphismCounts
import TranscendentalSyntaxMathlib.Algebra.ContextCardinals
import TranscendentalSyntaxMathlib.Algebra.OneIndexPresentations
import TranscendentalSyntaxMathlib.Algebra.Residuals
import TranscendentalSyntaxMathlib.ContractionSystems.Realisation

/-!
# Groupoids that separate selections

Paper I (Structure) at main 63647c06, Sections 4.3 and 4.4, for contraction systems: Proposition
4.20(4) (*Comparing selections*, `staging:prop:compare`, STR-402), and (ii) of Theorem 4.24 (*The
staging theorem*, `thm:staging`, STR-066) as printed on main, except for its remark "as in stellar
resolution", which rests on Lemma "Stellar resolution is a contraction system" and stays by hand;
with the proofs of the paper, but shorter ones for the first sentence of (4), which needs neither
the count of instances and links nor connectedness, and for the last clause of its second sentence,
which needs one automorphism where the paper takes `j`.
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
* **The second sentence of (4), but its last clause.** At the point over a configuration `C` on
  two positions `r` and `q` that form a pair, with `C/{{r, q}} = E₀` defined: the one instance with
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
* **The last clause of the second sentence of (4).** Let neither type of the pair be
  complementary to itself. Every link of an object over `E₀` then joins the position `r` of an
  instance to the position `q` of an instance, and every position is linked, so the object links
  `r` of each instance `i` to `q` of an instance `π i`, for a permutation `π` of its instances
  (`exists_mem_N_of_hom`, `exists_eq_of_mem_N`, `exists_perm_of_hom`). If `σ` gives the pair at
  most one mark, every mark is `1`, so `π` with identities on the members is an automorphism, the
  identity only if `π` is; and if `π` is the identity, every link joins two positions of one
  instance, so connectedness leaves one instance (`subsingleton_index_of_subsingleton_hom`, with
  `IndexedFamily.eq_of_eqvGen_meets_of_fst_eq`). So an object over `E₀` with a trivial group has
  degree `1` (`degree_eq_one_of_natCard_hom_self`), and an object of degree `1` has a trivial
  group for every selection (`natCard_hom_self_of_degree`): if `σ` gives the pair `k ≤ 1` marks,
  the classes over `E₀` with a trivial group are its `k` classes of degree `1`, and for every `σ'`
  they include its `k'` classes of degree `1`. An equivalence over `R_k`, keeping degrees or not,
  is a bijection between the classes over `E₀` with a trivial group on its two sides
  (`GroupoidOver.classesOverAutEquiv`, the paper's "an equivalence over `R_k` would induce a
  bijection between the classes over `E₀` that keeps automorphism groups up to isomorphism"), so
  `k' ≤ k` (`marks_le_of_equiv_classesOverAut`), and none relates the two executions if `k < k'`
  and `k ≤ 1` (`not_isEquivalence_of_marks_lt`): the last clause of
  `exists_not_keepsDegrees_of_marks_ne`.
* **(ii) of the theorem.** Expand is an equivalence over `R_k` that keeps degrees from the two
  stages to `Int_σ(X)` for the composite `σ`, so the invariants above pass between them. If (a)
  fails, the composite and the direct execution require different types of `L`
  (`required_inter_ne_of_not_stagingConditionA`); if (b) fails at two types, the composite gives
  their pair two marks and the direct execution one (`marks_of_not_coveringOn`), and `1 ≤ 1`
  (`exists_not_keepsDegrees_of_not_coveringAt`). Hence the two sentences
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
* "The classes over `E₀` with a trivial group" are `GroupoidOver.classesOverAut 1 E₀`, the classes
  over `E₀` whose objects have one automorphism; "keeps automorphism groups up to isomorphism" is
  read through the orders of the groups. An execution has an instance (`Execution.connected`), so
  no object without instances is counted: the counts are `k` and at least `k'`, as printed.
* "None exists at all" is read as "no equivalence over `R_k` relates", in both directions, and
  "neither type is complementary to itself" as `¬ Compl a a` and `¬ Compl b b`. "If neither of the
  two types at which (b) fails is complementary to itself" is read as: (b) fails at two such
  types.

Lean's proof of the last clause of (4) uses one automorphism, `(π, 1)`, where the paper takes the
`j` powers of `π`, so it needs neither that `π` is one cycle nor a case `k = 0`: every mark lies
between `1` and `k ≤ 1`, which for `k = 0` leaves no object over `E₀` at all.

The package declarations used are `Selection` with its fields `marks` and `required`, and
`IsFree` (`TranscendentalSyntaxMathlib/Algebra/Selections.lean`); `MapOver` with its field
`functor`, `GroupoidOver.Bundled` with its fields `Obj` and `over`, and the fields `proj` and
`degree` of a groupoid over a groupoid and its `degree_eq_of_hom`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); `isoClass`, `isoClass_eq_iff`,
`isoClass_out` and `nonempty_hom_out` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`);
`GroupoidOver.classesOver` (`TranscendentalSyntaxMathlib/Algebra/Characters.lean`);
`GroupoidOver.classesOverEquiv` (`TranscendentalSyntaxMathlib/Algebra/ContextCardinals.lean`);
`GroupoidOver.classesOverAut` and `GroupoidOver.classesOverAutEquiv`
(`TranscendentalSyntaxMathlib/Algebra/AutomorphismCounts.lean`); `OneIndex`, `OneIndex.star` and
`GroupoidOver.Bundled.oneIndex` (`TranscendentalSyntaxMathlib/Algebra/OneIndexPresentations.lean`);
`GroupoidOver.residuals`, `GroupoidOver.residuals_subset` and
`GroupoidOver.residuals_eq_of_essImage` (`TranscendentalSyntaxMathlib/Algebra/Residuals.lean`);
`IndexedFamily` with its fields `Index` and `member`, and `IndexedFamily.Hom.mk` with its field
`perm` and `IndexedFamily.Hom.ext'` (`TranscendentalSyntaxMathlib/Algebra/IndexedFamilies.lean`);
`ContractionSystem` with its fields
`Compl`, `typ` and `contract`, `Configurations` with its fields `S` and `C`, `isoMk`, `Unmatched`,
`Unmatched.emptyEquiv`, `Unmatched.mapEquiv`, `sym2Equiv`, `IsPair`, `Natural`, `TypesKept`,
`Local`, `Staged`, `ContractionSystem.GroupoidOver` and `ContractionSystem.MapOver`
(`TranscendentalSyntaxMathlib/ContractionSystems/PartialSystems.lean`);
`Marked` with its fields `y`, `N`, `c`, `isMatching`, `complete`, `one_le`, `le_marks` and
`eq_zero`, `Marked.Hom` with its fields `base`, `map_N` and `map_c` and `Marked.Hom.ext`, and
`pairTypes` (`TranscendentalSyntaxMathlib/ContractionSystems/MarkedMatchings.lean`); `typ_prod`,
`Family`, `Family.Pos`, `fam`, `Execution` with its fields `toMarked` and `connected`, and `int`
(`TranscendentalSyntaxMathlib/ContractionSystems/Families.lean`); `typesOn`, `pairSym_mk_of_compl`,
`symbolSelection`, `loneFamily`, `loneEquiv`, `transport_loneEquiv`,
`loneExecutionOfNotRequired` and `IndexedFamily.eq_of_eqvGen_meets_of_fst_eq`
(`TranscendentalSyntaxMathlib/ContractionSystems/Multiplicities.lean`);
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

/-- **An object of degree `1` has a trivial group** (Paper I, the proof of Proposition 4.20(4)): at
the point over a configuration, an object of `Int_σ` of degree `1` has one instance, and the point
has at most one morphism between two objects, so the object has only its identity. -/
theorem natCard_hom_self_of_degree {E : K.Configurations}
    (e : (int h2 σ (pointOver.{u, v, w, w', x, x'} K E)).Obj)
    (hd : (int h2 σ (pointOver K E)).over.degree e = 1) : Nat.card (e ⟶ e) = 1 := by
  have hcard : Fintype.card e.toMarked.y.Index = 1 := (Finset.card_eq_sum_ones _).trans hd
  have : Subsingleton e.toMarked.y.Index := Fintype.card_le_one_iff_subsingleton.1 hcard.le
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g => Marked.Hom.ext ?_⟩, ⟨𝟙 e⟩⟩
  exact IndexedFamily.Hom.ext' (Equiv.ext fun _ => Subsingleton.elim _ _) fun _ =>
    @Subsingleton.elim _ (pointOver_subsingleton_hom E _ _) _ _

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

include hrq in
/-- At the point over a configuration `C` on two positions `r` and `q`, every position of an object
of `Int_σ` over `C/{{r, q}}` is linked: `C/{{r, q}}` has no position. -/
theorem exists_mem_N_of_hom (e : (int h2 σ (pointOver.{u, v, w, w', x, x'} K C)).Obj)
    (he : Nonempty ((⟨Unmatched ({s(r, q)} : Finset (Sym2 C.S)), D⟩ : K.Configurations) ⟶
      (int h2 σ (pointOver K C)).over.proj.obj e)) (p : e.toMarked.y.Pos) :
    ∃ t ∈ e.toMarked.N, p ∈ t := by
  obtain ⟨f⟩ := he
  by_contra hn
  push Not at hn
  obtain ⟨r', hr'⟩ := f.toEquiv.symm ⟨p, hn⟩
  rcases hrq r' with rfl | rfl
  · exact hr' _ (Finset.mem_singleton_self _) (Sym2.mem_mk_left _ _)
  · exact hr' _ (Finset.mem_singleton_self _) (Sym2.mem_mk_right _ _)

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
  have hcard : Fintype.card e.toMarked.y.Index = 1 :=
    (Finset.card_eq_sum_ones _).trans hd
  obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.1 hcard
  have hpos : ∀ p : e.toMarked.y.Pos, p = ⟨v₀, r⟩ ∨ p = ⟨v₀, q⟩ := by
    rintro ⟨v, s⟩
    obtain rfl := hv₀ v
    rcases hrq s with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hlinked := exists_mem_N_of_hom h2 hrq e he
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
positions `r` and `q` that form a pair (Paper I, the proof of Proposition 4.20(4)), one for each
mark that `σ` gives the pair: the class of the one instance with its pair linked and the mark
`i + 1`. -/
noncomputable def finEquivClassesOver :
    Fin (σ.marks (K.pairTypes C.C s(r, q))) ≃
      (int h2 σ (pointOver.{u, v, w, w', x, x'} K C)).over.classesOver 1
        (⟨Unmatched ({s(r, q)} : Finset (Sym2 C.S)), D⟩ : K.Configurations) := by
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
  exact Equiv.ofBijective φ hφ

include hp hrq hD in
/-- **The classes of degree `1` over `C/{{r, q}}`** at the point over a configuration `C` on two
positions `r` and `q` that form a pair (Paper I, the proof of Proposition 4.20(4)): there are as
many as the marks that `σ` gives the pair, one for each mark. -/
theorem natCard_classesOver_int_pointOver :
    Nat.card ((int h2 σ (pointOver.{u, v, w, w', x, x'} K C)).over.classesOver 1
      (⟨Unmatched ({s(r, q)} : Finset (Sym2 C.S)), D⟩ : K.Configurations)) =
      σ.marks (K.pairTypes C.C s(r, q)) := by
  rw [← Nat.card_congr (finEquivClassesOver h2 hp hrq hD), Nat.card_eq_fintype_card,
    Fintype.card_fin]

include hrq in
/-- At the point over a configuration `C` on two positions `r` and `q`, neither of whose types is
complementary to itself, every link of an object of `Int_σ` joins the position `r` of an instance
to the position `q` of an instance: a link joins two complementary types. -/
theorem exists_eq_of_mem_N (hr : ¬ K.Compl (K.typ C.C r) (K.typ C.C r))
    (hq : ¬ K.Compl (K.typ C.C q) (K.typ C.C q))
    (e : (int h2 σ (pointOver.{u, v, w, w', x, x'} K C)).Obj) {t} (ht : t ∈ e.toMarked.N) :
    ∃ i i', t = s(⟨i, r⟩, ⟨i', q⟩) := by
  obtain ⟨⟨i, s⟩, ⟨i', s'⟩, -, rfl, hc⟩ := e.toMarked.isMatching.1 t ht
  rw [K.typ_prod, K.typ_prod] at hc
  rcases hrq s with rfl | rfl <;> rcases hrq s' with rfl | rfl
  · exact absurd hc hr
  · exact ⟨i, i', rfl⟩
  · exact ⟨i', i, Sym2.eq_swap⟩
  · exact absurd hc hq

include hp hrq in
/-- **The permutation of the instances** (Paper I, the proof of Proposition 4.20(4)): at the point
over a configuration `C` on two positions `r` and `q` that form a pair, neither of whose types is
complementary to itself, an object of `Int_σ` over `C/{{r, q}}` links the position `r` of
each instance `i` to the position `q` of an instance `π i`, for a permutation `π` of its
instances, and has no other link. -/
theorem exists_perm_of_hom (hr : ¬ K.Compl (K.typ C.C r) (K.typ C.C r))
    (hq : ¬ K.Compl (K.typ C.C q) (K.typ C.C q))
    (e : (int h2 σ (pointOver.{u, v, w, w', x, x'} K C)).Obj)
    (he : Nonempty ((⟨Unmatched ({s(r, q)} : Finset (Sym2 C.S)), D⟩ : K.Configurations) ⟶
      (int h2 σ (pointOver K C)).over.proj.obj e)) :
    ∃ π : e.toMarked.y.Index ≃ e.toMarked.y.Index,
      (∀ i, s(⟨i, r⟩, ⟨π i, q⟩) ∈ e.toMarked.N) ∧
        ∀ t ∈ e.toMarked.N, ∃ i, t = s(⟨i, r⟩, ⟨π i, q⟩) := by
  have hne : r ≠ q := by
    rintro rfl
    obtain ⟨a, b, hab, h, -⟩ := hp
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hab rfl
  have hlink : ∀ i, ∃ i', s(⟨i, r⟩, ⟨i', q⟩) ∈ e.toMarked.N := fun i => by
    obtain ⟨t, ht, hit⟩ := exists_mem_N_of_hom h2 hrq e he ⟨i, r⟩
    obtain ⟨j, j', rfl⟩ := exists_eq_of_mem_N h2 hrq hr hq e ht
    rcases Sym2.mem_iff.1 hit with h | h
    · obtain rfl : i = j := congrArg Sigma.fst h
      exact ⟨j', ht⟩
    · exact (hne (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).elim
  choose π hπ using hlink
  have huniq : ∀ i i₁ i₂, s(⟨i, r⟩, ⟨i₁, q⟩) ∈ e.toMarked.N →
      s(⟨i, r⟩, ⟨i₂, q⟩) ∈ e.toMarked.N → i₁ = i₂ := fun i i₁ i₂ h₁ h₂ => by
    by_contra hi
    refine e.toMarked.isMatching.2 _ h₁ _ h₂ (fun h => hi ?_) ⟨i, r⟩ (Sym2.mem_mk_left _ _)
      (Sym2.mem_mk_left _ _)
    exact congrArg Sigma.fst (Sym2.congr_right.1 h)
  have hinj : Function.Injective π := fun i₁ i₂ h => by
    by_contra hi
    have h₂ := hπ i₂
    rw [← h] at h₂
    refine e.toMarked.isMatching.2 _ (hπ i₁) _ h₂ (fun h' => hi ?_) ⟨π i₁, q⟩
      (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
    exact congrArg Sigma.fst (Sym2.congr_left.1 h')
  refine ⟨Equiv.ofBijective π ⟨hinj, Finite.surjective_of_injective hinj⟩, hπ, fun t ht => ?_⟩
  obtain ⟨i, i', rfl⟩ := exists_eq_of_mem_N h2 hrq hr hq e ht
  exact ⟨i, congrArg (fun j : e.toMarked.y.Index => (s(⟨i, r⟩, ⟨j, q⟩) : Sym2 e.toMarked.y.Pos))
    (huniq i i' (π i) ht (hπ i))⟩

include hp hrq in
/-- **An object over `C/{{r, q}}` with only its identity has one instance** (Paper I, the proof of
Proposition 4.20(4)), at the point over a configuration `C` on two positions `r` and `q` that form
a pair, neither of whose types is complementary to itself, when `σ` gives the pair at most one
mark. Every mark is then `1`, so the permutation `π` of the instances, with identities on the
members, is an automorphism, the identity only if `π` is; and if `π` is the identity, every link
joins two positions of one instance, so connectedness leaves one instance. -/
theorem subsingleton_index_of_subsingleton_hom (hk : σ.marks (K.pairTypes C.C s(r, q)) ≤ 1)
    (hr : ¬ K.Compl (K.typ C.C r) (K.typ C.C r)) (hq : ¬ K.Compl (K.typ C.C q) (K.typ C.C q))
    (e : (int h2 σ (pointOver.{u, v, w, w', x, x'} K C)).Obj)
    (he : Nonempty ((⟨Unmatched ({s(r, q)} : Finset (Sym2 C.S)), D⟩ : K.Configurations) ⟶
      (int h2 σ (pointOver K C)).over.proj.obj e))
    (h : Subsingleton (e ⟶ e)) : Subsingleton e.toMarked.y.Index := by
  obtain ⟨π, hπ, hform⟩ := exists_perm_of_hom h2 hp hrq hr hq e he
  by_cases hid : π = Equiv.refl _
  · subst hid
    refine ⟨fun i i' => IndexedFamily.eq_of_eqvGen_meets_of_fst_eq
      (fun P hP p hpP p' hp'P => ?_) (e.connected.2 i i')⟩
    obtain ⟨i₀, rfl⟩ := hform P hP
    rcases Sym2.mem_iff.1 hpP with rfl | rfl <;> rcases Sym2.mem_iff.1 hp'P with rfl | rfl <;> rfl
  · let base : e.toMarked.y ⟶ e.toMarked.y := IndexedFamily.Hom.mk π fun _ => 𝟙 _
    have hmapN : e.toMarked.N.map
        (sym2Equiv ((fam (pointOver K C)).over.proj.map base).toEquiv).toEmbedding =
          e.toMarked.N := by
      refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) (Finset.card_map _).ge
      obtain ⟨t', ht', rfl⟩ := Finset.mem_map.1 ht
      obtain ⟨i, rfl⟩ := hform t' ht'
      exact hπ (π i)
    have hc1 : ∀ t ∈ e.toMarked.N, e.toMarked.c t = 1 := fun t ht => by
      have h1 := e.toMarked.one_le t ht
      have hle := e.toMarked.le_marks t ht
      obtain ⟨i, rfl⟩ := hform t ht
      have hty : K.pairTypes ((fam (pointOver K C)).over.proj.obj e.toMarked.y).C
          s(⟨i, r⟩, ⟨π i, q⟩) = K.pairTypes C.C s(r, q) := pairTypes_fam _ _ _
      rw [hty] at hle
      omega
    have hmapc : ∀ t, e.toMarked.c (Sym2.map ((fam (pointOver K C)).over.proj.map base).toEquiv t) =
        e.toMarked.c t := fun t => by
      by_cases ht : t ∈ e.toMarked.N
      · have ht' : Sym2.map ((fam (pointOver K C)).over.proj.map base).toEquiv t ∈
            e.toMarked.N := by
          rw [← hmapN]
          exact Finset.mem_map_of_mem _ ht
        rw [hc1 _ ht', hc1 _ ht]
      · have ht' : Sym2.map ((fam (pointOver K C)).over.proj.map base).toEquiv t ∉
            e.toMarked.N := by
          rw [← hmapN]
          exact fun h' => ht ((Finset.mem_map' _).1 h')
        rw [e.toMarked.eq_zero _ ht', e.toMarked.eq_zero _ ht]
    let g : e ⟶ e := (⟨base, hmapN, hmapc⟩ : Marked.Hom e.toMarked e.toMarked)
    exact (hid (congrArg (fun f : e ⟶ e => IndexedFamily.Hom.perm (Marked.Hom.base f))
      (Subsingleton.elim g (𝟙 e)))).elim

include hp hrq in
/-- **An object over `C/{{r, q}}` with a trivial group has degree `1`** (Paper I, the proof of
Proposition 4.20(4)), at the point over a configuration `C` on two positions `r` and `q` that form
a pair, neither of whose types is complementary to itself, when `σ` gives the pair at most one
mark: it has one instance, as it has at least one. -/
theorem degree_eq_one_of_natCard_hom_self (hk : σ.marks (K.pairTypes C.C s(r, q)) ≤ 1)
    (hr : ¬ K.Compl (K.typ C.C r) (K.typ C.C r)) (hq : ¬ K.Compl (K.typ C.C q) (K.typ C.C q))
    (e : (int h2 σ (pointOver.{u, v, w, w', x, x'} K C)).Obj)
    (he : Nonempty ((⟨Unmatched ({s(r, q)} : Finset (Sym2 C.S)), D⟩ : K.Configurations) ⟶
      (int h2 σ (pointOver K C)).over.proj.obj e))
    (h1 : Nat.card (e ⟶ e) = 1) : (int h2 σ (pointOver K C)).over.degree e = 1 := by
  have := subsingleton_index_of_subsingleton_hom h2 hp hrq hk hr hq e he
    (Nat.card_eq_one_iff_unique.1 h1).1
  have hcard : (int h2 σ (pointOver K C)).over.degree e = Fintype.card e.toMarked.y.Index :=
    (Finset.card_eq_sum_ones _).symm
  rw [hcard]
  exact le_antisymm (Fintype.card_le_one_iff_subsingleton.2 this)
    (Fintype.card_pos_iff.2 e.connected.1)

include hp hrq hD in
/-- **The classes over `C/{{r, q}}` with a trivial group** (Paper I, the proof of Proposition
4.20(4)), at the point over a configuration `C` on two positions `r` and `q` that form a pair,
neither of whose types is complementary to itself: if `σ` gives the pair `k ≤ 1` marks, they are
the `k` classes of degree `1`, and for every `σ'` they include the classes of degree `1`; so a
bijection from those of `σ'` to those of `σ` gives `k' ≤ k`. -/
theorem marks_le_of_equiv_classesOverAut {σ' : Selection ℕ Ty}
    (hk : σ.marks (K.pairTypes C.C s(r, q)) ≤ 1)
    (hr : ¬ K.Compl (K.typ C.C r) (K.typ C.C r)) (hq : ¬ K.Compl (K.typ C.C q) (K.typ C.C q))
    (ε : (int h2 σ' (pointOver.{u, v, w, w', x, x'} K C)).over.classesOverAut 1
        (⟨Unmatched ({s(r, q)} : Finset (Sym2 C.S)), D⟩ : K.Configurations) ≃
      (int h2 σ (pointOver K C)).over.classesOverAut 1
        (⟨Unmatched ({s(r, q)} : Finset (Sym2 C.S)), D⟩ : K.Configurations)) :
    σ'.marks (K.pairTypes C.C s(r, q)) ≤ σ.marks (K.pairTypes C.C s(r, q)) := by
  let ι : (int h2 σ' (pointOver.{u, v, w, w', x, x'} K C)).over.classesOver 1
      (⟨Unmatched ({s(r, q)} : Finset (Sym2 C.S)), D⟩ : K.Configurations) →
      (int h2 σ (pointOver K C)).over.classesOver 1
        (⟨Unmatched ({s(r, q)} : Finset (Sym2 C.S)), D⟩ : K.Configurations) := fun κ =>
    ⟨(ε ⟨κ.1, natCard_hom_self_of_degree h2 κ.1.out κ.2.1, κ.2.2⟩).1,
      degree_eq_one_of_natCard_hom_self h2 hp hrq hk hr hq _ (ε _).2.2 (ε _).2.1, (ε _).2.2⟩
  have hι : Function.Injective ι := fun κ κ' h => by
    have h0 : (ε ⟨κ.1, natCard_hom_self_of_degree h2 κ.1.out κ.2.1, κ.2.2⟩).1 =
        (ε ⟨κ'.1, natCard_hom_self_of_degree h2 κ'.1.out κ'.2.1, κ'.2.2⟩).1 :=
      Subtype.mk.inj h
    exact Subtype.ext (Subtype.mk.inj (ε.injective (Subtype.ext h0)))
  exact ((natCard_classesOver_int_pointOver h2 hp hrq hD).symm.le.trans
    (@Nat.card_le_card_of_injective _ _ (Finite.of_equiv _ (finEquivClassesOver h2 hp hrq hD)) ι
      hι)).trans (natCard_classesOver_int_pointOver h2 hp hrq hD).le

include hp hrq hD in
/-- **The last clause of the second sentence of Proposition 4.20(4)** at the point (Paper I,
`staging:prop:compare`, STR-402): at the point over a configuration `C` on two positions `r` and
`q` that form a pair, neither of whose types is complementary to itself, if `σ` gives the pair at
most one mark and fewer than `σ'`, no equivalence over `R_k` relates `Int_σ` and `Int_{σ'}` of
the point, keeping degrees or not: it would give a bijection between the classes over
`C/{{r, q}}` with a trivial group. -/
theorem not_isEquivalence_of_marks_lt {σ' : Selection ℕ Ty}
    (hr : ¬ K.Compl (K.typ C.C r) (K.typ C.C r)) (hq : ¬ K.Compl (K.typ C.C q) (K.typ C.C q))
    (hk : σ.marks (K.pairTypes C.C s(r, q)) ≤ 1)
    (hlt : σ.marks (K.pairTypes C.C s(r, q)) < σ'.marks (K.pairTypes C.C s(r, q))) :
    (∀ F : MapOver (int h2 σ (pointOver.{u, v, w, w', x, x'} K C)) (int h2 σ' (pointOver K C)),
      ¬ F.functor.IsEquivalence) ∧
      ∀ F : MapOver (int h2 σ' (pointOver.{u, v, w, w', x, x'} K C)) (int h2 σ (pointOver K C)),
        ¬ F.functor.IsEquivalence :=
  ⟨fun F _ => (marks_le_of_equiv_classesOverAut h2 hp hrq hD hk hr hq
      (GroupoidOver.classesOverAutEquiv F 1 _).symm).not_gt hlt,
    fun F _ => (marks_le_of_equiv_classesOverAut h2 hp hrq hD hk hr hq
      (GroupoidOver.classesOverAutEquiv F 1 _)).not_gt hlt⟩

end PointPair

/-- **Proposition 4.20(4)**, its second sentence (Paper I, `staging:prop:compare`, STR-402): if
the system satisfies (C2) and (R_L), and `σ` and `σ'` give two complementary types `a, b ∈ L` the
numbers of marks `k ≠ k'`, there is a groupoid `X` over `R_k^L` with one object and one morphism,
and its object of degree `1`, for which no equivalence over `R_k` that keeps degrees relates
`Int_σ(X)` and `Int_{σ'}(X)`; and none at all if `min(k, k') ≤ 1` and neither type is
complementary to itself. `X` is the point over a configuration `C` on two positions, of types `a`
and `b`, that contracts along its pair to `E₀`: the two executions have `k` and `k'` classes of
degree `1` over `E₀`, and under the last condition `k` and at least `k'`, say, with a trivial
group. -/
theorem exists_not_keepsDegrees_of_marks_ne {L : Set Ty} (hR : K.RealisedOn L)
    {σ' : Selection ℕ Ty} {a b : Ty} (ha : a ∈ L) (hb : b ∈ L) (hab : K.Compl a b)
    (hk : σ.marks s(a, b) ≠ σ'.marks s(a, b)) :
    ∃ X : GroupoidOver.{u, v, w, w', x, x'} K, OverTypes L X ∧ Nonempty (Unique X.Obj) ∧
      (∀ z z' : X.Obj, Subsingleton (z ⟶ z')) ∧ (∀ z, X.over.degree z = 1) ∧
      (∀ F : MapOver (int h2 σ X) (int h2 σ' X), F.functor.IsEquivalence →
        ¬ ∀ e, (int h2 σ' X).over.degree (F.functor.obj e) = (int h2 σ X).over.degree e) ∧
      (∀ F : MapOver (int h2 σ' X) (int h2 σ X), F.functor.IsEquivalence →
        ¬ ∀ e, (int h2 σ X).over.degree (F.functor.obj e) = (int h2 σ' X).over.degree e) ∧
      (min (σ.marks s(a, b)) (σ'.marks s(a, b)) ≤ 1 → ¬ K.Compl a a → ¬ K.Compl b b →
        (∀ F : MapOver (int h2 σ X) (int h2 σ' X), ¬ F.functor.IsEquivalence) ∧
          ∀ F : MapOver (int h2 σ' X) (int h2 σ X), ¬ F.functor.IsEquivalence) := by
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
    pointOver_subsingleton_hom C, fun _ => rfl, fun F hF hd => ?_, fun F hF hd => ?_,
    fun hmin haa hbb => ?_⟩
  · rcases hrq r' with rfl | rfl
    · rw [hr]; exact ha
    · rw [hq]; exact hb
  · exact hk ((hcount σ).symm.trans ((Nat.card_congr
      (GroupoidOver.classesOverEquiv F hd 1 _)).trans (hcount σ')))
  · exact hk ((hcount σ).symm.trans ((Nat.card_congr
      (GroupoidOver.classesOverEquiv F hd 1 _)).symm.trans (hcount σ')))
  · have hr' : ¬ K.Compl (K.typ C.C r) (K.typ C.C r) := by rw [hr]; exact haa
    have hq' : ¬ K.Compl (K.typ C.C q) (K.typ C.C q) := by rw [hq]; exact hbb
    rw [← htypes] at hk hmin
    rcases lt_or_gt_of_ne hk with hlt | hlt
    · exact not_isEquivalence_of_marks_lt h2 hp hrq hD hr' hq'
        (by rwa [min_eq_left hlt.le] at hmin) hlt
    · exact (not_isEquivalence_of_marks_lt h2 hp hrq hD hr' hq'
        (by rwa [min_eq_right hlt.le] at hmin) hlt).symm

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
/-- **(b) fails at two types** (Paper I, the proof of Theorem 4.24(ii), `thm:staging`, STR-066):
if the system satisfies (C1)–(C4) and (R_L), and (b) fails at two types `a` and `b`
(`¬ CoveringAt L (A ∩ B) R₁ a b`: they lie in `L` and are complementary, `a` lies on `A ∩ B`, and
neither lies in `R₁`), there is a groupoid `X` over `R_k^L` with one object and one morphism, and
its object of degree `1`, for which no equivalence over `R_k` that keeps degrees relates the two
stages `Int_{(B, R₂)}(Int_{(A, R₁)}(X))` and the direct execution `Int_{(A ∪ B, R₂)}(X)`; and none
at all if neither type is complementary to itself. Expand relates the two stages and `Int_σ(X)`
for the composite `σ`, keeping degrees, and the composite gives the pair two marks, the direct
execution one. -/
theorem exists_not_keepsDegrees_of_not_coveringAt (hR : K.RealisedOn L) {a b : Ty}
    (hnc : ¬ K.CoveringAt L (A ∩ B) R₁ a b) :
    ∃ X : GroupoidOver.{u, v, w, w', x, x'} K, OverTypes L X ∧ Nonempty (Unique X.Obj) ∧
      (∀ z z' : X.Obj, Subsingleton (z ⟶ z')) ∧ (∀ z, X.over.degree z = 1) ∧
      (∀ F : MapOver (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X))
        (int h2 (K.symbolSelection R₂ (A ∪ B)) X), F.functor.IsEquivalence →
          ¬ ∀ e, (int h2 (K.symbolSelection R₂ (A ∪ B)) X).over.degree (F.functor.obj e) =
            (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X)).over.degree e) ∧
      (∀ F : MapOver (int h2 (K.symbolSelection R₂ (A ∪ B)) X)
        (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X)),
          F.functor.IsEquivalence →
            ¬ ∀ e, (int h2 (K.symbolSelection R₂ B)
              (int h2 (K.symbolSelection R₁ A) X)).over.degree (F.functor.obj e) =
                (int h2 (K.symbolSelection R₂ (A ∪ B)) X).over.degree e) ∧
      (¬ K.Compl a a → ¬ K.Compl b b →
        (∀ F : MapOver (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X))
          (int h2 (K.symbolSelection R₂ (A ∪ B)) X), ¬ F.functor.IsEquivalence) ∧
        ∀ F : MapOver (int h2 (K.symbolSelection R₂ (A ∪ B)) X)
          (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X)),
            ¬ F.functor.IsEquivalence) := by
  simp only [CoveringAt, Classical.not_imp, not_or] at hnc
  obtain ⟨ha, hbL, hab, haAB, haR, hbR⟩ := hnc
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
    pointOver_subsingleton_hom C, fun _ => rfl, fun F hF hd => ?_, fun F hF hd => ?_,
    fun haa hbb => ?_⟩
  · rcases hrq r' with rfl | rfl
    · rw [hr]; exact ha
    · rw [hq]; exact hbL
  · have := ((Nat.card_congr (GroupoidOver.classesOverEquiv F hd 1 _)).symm.trans hT).symm.trans
      ((hcount _).trans h1m)
    omega
  · have := ((Nat.card_congr (GroupoidOver.classesOverEquiv F hd 1 _)).trans hT).symm.trans
      ((hcount _).trans h1m)
    omega
  · have hr' : ¬ K.Compl (K.typ C.C r) (K.typ C.C r) := by rw [hr]; exact haa
    have hq' : ¬ K.Compl (K.typ C.C q) (K.typ C.C q) := by rw [hq]; exact hbb
    have hd₁ := congrArg (K.symbolSelection R₂ (A ∪ B)).marks htypes
    have hd₂ := congrArg (K.symbolSelection R₁ A * K.symbolSelection R₂ B).marks htypes
    have hk : (K.symbolSelection R₂ (A ∪ B)).marks (K.pairTypes C.C s(r, q)) ≤ 1 := by omega
    have hlt : (K.symbolSelection R₂ (A ∪ B)).marks (K.pairTypes C.C s(r, q)) <
        (K.symbolSelection R₁ A * K.symbolSelection R₂ B).marks (K.pairTypes C.C s(r, q)) := by
      omega
    have hE := GroupoidOver.classesOverAutEquiv (expand h1 h2 h3 h4
      (σ := K.symbolSelection R₁ A) (σ' := K.symbolSelection R₂ B)
        (X := pointOver.{u, v, w, w', x, x'} K C)) 1
          (⟨Unmatched ({s(r, q)} : Finset (Sym2 C.S)), D⟩ : K.Configurations)
    exact ⟨fun F _ => (marks_le_of_equiv_classesOverAut h2 hp hrq hD hk hr' hq'
        (hE.symm.trans (GroupoidOver.classesOverAutEquiv F 1 _))).not_gt hlt,
      fun F _ => (marks_le_of_equiv_classesOverAut h2 hp hrq hD hk hr' hq'
        (hE.symm.trans (GroupoidOver.classesOverAutEquiv F 1 _).symm)).not_gt hlt⟩

include h1 h3 h4 in
/-- **Theorem 4.24(ii)** as printed on main, its sentence on (b) (Paper I, `thm:staging`,
STR-066): if (b) fails and the system satisfies (C1)–(C4) and (R_L), there is a groupoid `X` over
`R_k^L` with one object and one morphism, and its object of degree `1`, for which no equivalence
over `R_k` that keeps degrees relates the two stages `Int_{(B, R₂)}(Int_{(A, R₁)}(X))` and the
direct execution `Int_{(A ∪ B, R₂)}(X)`; and none at all if (b) fails at two types neither of
which is complementary to itself. `X` is the point of `exists_not_keepsDegrees_of_not_coveringAt`
at two types at which (b) fails, chosen with neither complementary to itself when there are such
types. -/
theorem exists_not_keepsDegrees_of_not_coveringOn (hR : K.RealisedOn L)
    (hb : ¬ K.CoveringOn L (A ∩ B) R₁) :
    ∃ X : GroupoidOver.{u, v, w, w', x, x'} K, OverTypes L X ∧ Nonempty (Unique X.Obj) ∧
      (∀ z z' : X.Obj, Subsingleton (z ⟶ z')) ∧ (∀ z, X.over.degree z = 1) ∧
      (∀ F : MapOver (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X))
        (int h2 (K.symbolSelection R₂ (A ∪ B)) X), F.functor.IsEquivalence →
          ¬ ∀ e, (int h2 (K.symbolSelection R₂ (A ∪ B)) X).over.degree (F.functor.obj e) =
            (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X)).over.degree e) ∧
      (∀ F : MapOver (int h2 (K.symbolSelection R₂ (A ∪ B)) X)
        (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X)),
          F.functor.IsEquivalence →
            ¬ ∀ e, (int h2 (K.symbolSelection R₂ B)
              (int h2 (K.symbolSelection R₁ A) X)).over.degree (F.functor.obj e) =
                (int h2 (K.symbolSelection R₂ (A ∪ B)) X).over.degree e) ∧
      ((∃ a b, ¬ K.CoveringAt L (A ∩ B) R₁ a b ∧ ¬ K.Compl a a ∧ ¬ K.Compl b b) →
        (∀ F : MapOver (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X))
          (int h2 (K.symbolSelection R₂ (A ∪ B)) X), ¬ F.functor.IsEquivalence) ∧
        ∀ F : MapOver (int h2 (K.symbolSelection R₂ (A ∪ B)) X)
          (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X)),
            ¬ F.functor.IsEquivalence) := by
  by_cases hgood : ∃ a b, ¬ K.CoveringAt L (A ∩ B) R₁ a b ∧ ¬ K.Compl a a ∧ ¬ K.Compl b b
  · obtain ⟨a, b, hnc, haa, hbb⟩ := hgood
    obtain ⟨X, hX₁, hX₂, hX₃, hX₄, hX₅, hX₆, hX₇⟩ :=
      exists_not_keepsDegrees_of_not_coveringAt h1 h2 h3 h4 (R₂ := R₂) hR hnc
    exact ⟨X, hX₁, hX₂, hX₃, hX₄, hX₅, hX₆, fun _ => hX₇ haa hbb⟩
  · have hb' := mt K.coveringOn_iff_forall_coveringAt.2 hb
    simp only [not_forall] at hb'
    obtain ⟨a, b, hnc⟩ := hb'
    obtain ⟨X, hX₁, hX₂, hX₃, hX₄, hX₅, hX₆, -⟩ :=
      exists_not_keepsDegrees_of_not_coveringAt h1 h2 h3 h4 (R₂ := R₂) hR hnc
    exact ⟨X, hX₁, hX₂, hX₃, hX₄, hX₅, hX₆, fun h => absurd h hgood⟩

end Staging

end ContractionSystem

end Contraction
