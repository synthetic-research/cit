import TranscendentalSyntaxMathlib.ContractionSystems.StagingSubstitution
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.StellarSystemAxioms

/-!
# Multiplicities and the polynomial of execution in stellar resolution

The stellar forms of three theorems of Paper I (Structure) at main e351704d, for groupoids over
`R_c` on finite types of positions. Each is the form for contraction systems, proved over `R_k` in
`ContractionSystems/Multiplicities.lean`, `ContractionSystems/ExecutionPolynomial.lean` and
`ContractionSystems/StagingSubstitution.lean`, taken at stellar resolution (`stellarSystem`) with
the laws it needs among (C1)–(C4) (`stellarSystem_typesKept`, `stellarSystem_natural`,
`stellarSystem_local` and `stellarSystem_staged`).

* Theorem 4.34 (STR-076), *Staging adds multiplicities*, its last sentence: in stellar resolution
  `Int_{m',R}(Int_{m,R}(X)) ≃ Int_{m+m',R}(X)` for every requirement `R` and every groupoid `X`
  over `R_c`. Expansion of multiplicities is an equivalence over `R_c`
  (`stellarSystem_expandMult_isEquivalence`) that keeps weights and degrees
  (`stellarSystem_expandMult_keeps`).
* Theorem 5.11 (STR-095), *Execution is a polynomial functor*, in stellar resolution: for every
  groupoid `X` over `R_c`, `Φ^m_X : P_{m,R}(X) → Int_{m,R}(X)` is an equivalence over `R_c`
  (`stellarSystem_polyExtToInt_isEquivalence`), surjective on objects
  (`stellarSystem_polyExtToInt_surjective`), whose bijections on residuals are the restrictions
  of the map of occurrences `(v, r) ↦ (v, ω_v(r))` (`stellarSystem_polyExtToInt_pos`); it keeps
  weights and degrees (`stellarSystem_polyExtToInt_keeps`) and is natural in maps over `R_c`
  (`stellarSystem_polyExtToInt_naturality`); and at the generic programme `Φ^m_{R_c} ∘ η = Id`
  (`stellarSystem_etaOver_comp_polyExtToInt`).
* Theorem 5.15 (STR-099), *Staging is substitution of polynomials*, in stellar resolution: the
  functor on shapes of the expansion morphism, a cartesian morphism, is an equivalence
  (`stellarSystem_expandShapes_isEquivalence`), so `P_{m',R} ∘ P_{m,R} ≃ P_{m+m',R}`; and for
  every groupoid `X` over `R_c`, `Θ^{m,m'}_X` is an equivalence over `R_c`
  (`stellarSystem_substExpand_isEquivalence`) that keeps weights and degrees
  (`stellarSystem_substExpand_keeps`), natural in maps over `R_c`
  (`stellarSystem_substExpand_naturality`), and expansion under the representations
  (`stellarSystem_substExpand_comp_polyExtToInt`).

Readings. Since `E : R_c → R_k` is full, faithful and surjective on objects, the paper writes
`R_c` for `R_k` in the stellar instance (Paper I, after Lemma 4.5): a groupoid over `R_c` there is
a groupoid over `R_k` of stellar resolution, `ContractionSystem.GroupoidOver` at `stellarSystem`,
as in `Lists/ConfigurationAlgebra/StellarSums.lean`. A groupoid over `R_c` in the bundled form
`StellarList.GroupoidOver` is one through `E` (`StellarList.GroupoidOver.overConfigurations`, in
`Lists/ConfigurationAlgebra/StellarGroupoids.lean`). In stellar resolution `Int_{m,R}(X)` is
`Int_{(m, R)}(X)` (Paper I, after Lemma 4.12), so `P_{m,R}` is `P_{(m, R)}`. `R` is any set of
labels, `Label` being the expressions up to renaming, so any set of expressions closed under
renaming. A groupoid over `R_k` here has finite hom-sets, weights and degrees: Theorems 5.11 and
5.15 are stated for every groupoid over `R_c` of Definition 5.2, and those whose hom-sets are not
all finite are not covered.

The package declarations used are, from `TranscendentalSyntaxMathlib/Algebra/`:
`GroupoidPolynomial.Shape` and `GroupoidPolynomial.groupoid` (`GroupoidPolynomials.lean`);
`GroupoidOver.Bundled.Obj`, `GroupoidOver.Bundled.groupoid`, `GroupoidOver.Bundled.over`,
`GroupoidOver.proj`, `MapOver`, `MapOver.Keeps`, `MapOver.comp`, `MapOver.functor` and `MapOver.id`
(`GroupoidsOver.lean`); `GroupoidPolynomial.Extension`, `GroupoidPolynomial.Extension.instGroupoid`,
`GroupoidPolynomial.Extension.map`, `GroupoidPolynomial.Extension.over` and
`GroupoidPolynomial.Extension.shape` (`PolynomialExtensions.lean`);
`GroupoidPolynomial.CartesianMorphism.shape` (`PolynomialMorphisms.lean`); and
`GroupoidPolynomial.subst` (`PolynomialSubstitution.lean`). From
`TranscendentalSyntaxMathlib/ContractionSystems/`: `ContractionSystem.etaOver`,
`ContractionSystem.etaOver_comp_polyExtToInt`, `ContractionSystem.executionPolynomial`,
`ContractionSystem.framePos`, `ContractionSystem.polyExt`, `ContractionSystem.polyExtToInt`,
`ContractionSystem.polyExtToInt_isEquivalence`, `ContractionSystem.polyExtToInt_keeps`,
`ContractionSystem.polyExtToInt_naturality`, `ContractionSystem.polyExtToInt_surjective` and
`ContractionSystem.polyFamily` (`ExecutionPolynomial.lean`); `ContractionSystem.Execution`,
`ContractionSystem.Execution.instGroupoid`, `ContractionSystem.Execution.toMarked`,
`ContractionSystem.Execution.toMarkedFunctor`, `ContractionSystem.Family.Pos`,
`ContractionSystem.fam`, `ContractionSystem.int` and `ContractionSystem.intMap` (`Families.lean`);
`ContractionSystem.MapOver.pos`, `ContractionSystem.Marked`, `ContractionSystem.Marked.N`,
`ContractionSystem.Marked.instGroupoid` and `ContractionSystem.Marked.y` (`MarkedMatchings.lean`);
`ContractionSystem.configurationsOver`, `ContractionSystem.expandMult`,
`ContractionSystem.expandMult_isEquivalence`, `ContractionSystem.expandMult_keeps`,
`ContractionSystem.multiplicitySelection` and `ContractionSystem.multiplicitySelection_add`
(`Multiplicities.lean`); `ContractionSystem.Configurations`, `ContractionSystem.Configurations.S`,
`ContractionSystem.GroupoidOver`, `ContractionSystem.MapOver`,
`ContractionSystem.instGroupoidConfigurations` and `Unmatched` (`PartialSystems.lean`); and
`ContractionSystem.expandShapes_isEquivalence`, `ContractionSystem.expansionMorphism`,
`ContractionSystem.substExpand`, `ContractionSystem.substExpand_comp_polyExtToInt`,
`ContractionSystem.substExpand_isEquivalence`, `ContractionSystem.substExpand_keeps` and
`ContractionSystem.substExpand_naturality` (`StagingSubstitution.lean`). From
`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`: `Label`
(`PlacedLabelledConfiguration.lean`); `StellarConfiguration` and `stellarSystem`
(`StellarSystem.lean`); and `stellarSystem_local`, `stellarSystem_natural`, `stellarSystem_staged`
and `stellarSystem_typesKept` (`StellarSystemAxioms.lean`). No core declaration is used.
-/

namespace Contraction

universe u v x x' y y'

variable {Symbol : Type u} (R : Set (Label Symbol)) (m m' : Symbol → ℕ)
  (X : ContractionSystem.GroupoidOver.{v, max u v, u, u, x, x'} (stellarSystem.{u, v} Symbol))

/-- **Staging adds multiplicities in stellar resolution** (Paper I at main e351704d, Theorem 4.34,
STR-076, its last sentence): for every requirement `R`, multiplicities `m` and `m'` and groupoid
`X` over `R_c`, expansion `Int_{m',R}(Int_{m,R}(X)) → Int_{m+m',R}(X)` is an equivalence over
`R_c`. -/
theorem stellarSystem_expandMult_isEquivalence :
    (ContractionSystem.expandMult stellarSystem_typesKept stellarSystem_natural
      stellarSystem_local stellarSystem_staged R m m' (X := X)).functor.IsEquivalence :=
  ContractionSystem.expandMult_isEquivalence _ _ _ _ R m m'

/-- **The expansion of multiplicities keeps weights and degrees** in stellar resolution (Paper I
at main e351704d, Theorem 4.34, STR-076, its last sentence): with
`stellarSystem_expandMult_isEquivalence`, `Int_{m',R}(Int_{m,R}(X)) ≃ Int_{m+m',R}(X)`. -/
theorem stellarSystem_expandMult_keeps :
    (ContractionSystem.expandMult stellarSystem_typesKept stellarSystem_natural
      stellarSystem_local stellarSystem_staged R m m' (X := X)).Keeps :=
  ContractionSystem.expandMult_keeps _ _ _ _ R m m'

/-- **Execution is a polynomial functor in stellar resolution** (Paper I at main e351704d,
Theorem 5.11, STR-095): for every groupoid `X` over `R_c`, `Φ^m_X : P_{m,R}(X) → Int_{m,R}(X)` is
an equivalence over `R_c`. -/
theorem stellarSystem_polyExtToInt_isEquivalence :
    (ContractionSystem.polyExtToInt stellarSystem_natural
      ((stellarSystem.{u, v} Symbol).multiplicitySelection R m) X).functor.IsEquivalence :=
  ContractionSystem.polyExtToInt_isEquivalence

/-- **`Φ^m_X` is surjective on objects** in stellar resolution (Paper I at main e351704d,
Theorem 5.11, STR-095). -/
theorem stellarSystem_polyExtToInt_surjective :
    Function.Surjective (ContractionSystem.polyExtToInt stellarSystem_natural
      ((stellarSystem.{u, v} Symbol).multiplicitySelection R m) X).functor.obj :=
  ContractionSystem.polyExtToInt_surjective

/-- **The bijections of `Φ^m_X` on residuals** in stellar resolution (Paper I at main e351704d,
Theorem 5.11, STR-095): the restrictions of the map of occurrences `(v, r) ↦ (v, ω_v(r))`, the
frames. -/
theorem stellarSystem_polyExtToInt_pos
    (e : (ContractionSystem.polyExt stellarSystem_natural
      ((stellarSystem.{u, v} Symbol).multiplicitySelection R m) X).Obj)
    (r : Unmatched e.shape.toMarked.N) :
    ((ContractionSystem.polyExtToInt stellarSystem_natural
      ((stellarSystem.{u, v} Symbol).multiplicitySelection R m) X).pos e r).1 =
      ContractionSystem.framePos e r.1 :=
  rfl

/-- **`Φ^m_X` keeps weights and degrees** in stellar resolution (Paper I at main e351704d,
Theorem 5.11, STR-095). -/
theorem stellarSystem_polyExtToInt_keeps :
    (ContractionSystem.polyExtToInt stellarSystem_natural
      ((stellarSystem.{u, v} Symbol).multiplicitySelection R m) X).Keeps :=
  ContractionSystem.polyExtToInt_keeps

/-- **`Φ^m` is natural** in stellar resolution (Paper I at main e351704d, Theorem 5.11, STR-095):
`Φ^m_Y ∘ P_{m,R}(G, a) = G_* ∘ Φ^m_X` as maps over `R_c`, for every map `(G, a) : X → Y` over
`R_c`. -/
theorem stellarSystem_polyExtToInt_naturality
    {Y : ContractionSystem.GroupoidOver.{v, max u v, u, u, y, y'} (stellarSystem.{u, v} Symbol)}
    (F : ContractionSystem.MapOver X Y) :
    (GroupoidPolynomial.Extension.map (ContractionSystem.executionPolynomial stellarSystem_natural
        ((stellarSystem.{u, v} Symbol).multiplicitySelection R m)) F).comp
        (ContractionSystem.polyExtToInt stellarSystem_natural
          ((stellarSystem.{u, v} Symbol).multiplicitySelection R m) Y) =
      (ContractionSystem.polyExtToInt stellarSystem_natural
          ((stellarSystem.{u, v} Symbol).multiplicitySelection R m) X).comp
        (ContractionSystem.intMap F stellarSystem_natural
          ((stellarSystem.{u, v} Symbol).multiplicitySelection R m)) :=
  ContractionSystem.polyExtToInt_naturality F

/-- **`Φ^m_{R_c} ∘ η = Id` at the generic programme** in stellar resolution (Paper I at main
e351704d, Theorem 5.11, STR-095): `R_c` over itself, as maps over `R_c`. -/
theorem stellarSystem_etaOver_comp_polyExtToInt :
    (ContractionSystem.etaOver stellarSystem_natural
        ((stellarSystem.{u, v} Symbol).multiplicitySelection R m)).comp
        (ContractionSystem.polyExtToInt stellarSystem_natural
          ((stellarSystem.{u, v} Symbol).multiplicitySelection R m)
          (ContractionSystem.configurationsOver (stellarSystem.{u, v} Symbol))) =
      MapOver.id (ContractionSystem.int stellarSystem_natural
        ((stellarSystem.{u, v} Symbol).multiplicitySelection R m)
        (ContractionSystem.configurationsOver (stellarSystem.{u, v} Symbol))).over :=
  ContractionSystem.etaOver_comp_polyExtToInt

/-- **The expansion of shapes is an equivalence** in stellar resolution (Paper I at main
e351704d, Theorem 5.15(1), STR-099): the expansion morphism `ε_{m,m'} : P_{m'} ∘ P_m → P_{m+m'}`
is a cartesian morphism whose functor on shapes is an equivalence, so
`P_{m',R} ∘ P_{m,R} ≃ P_{m+m',R}`. -/
theorem stellarSystem_expandShapes_isEquivalence :
    (ContractionSystem.expansionMorphism stellarSystem_typesKept stellarSystem_natural
      stellarSystem_local stellarSystem_staged
      ((stellarSystem.{u, v} Symbol).multiplicitySelection_add R m m')).shape.IsEquivalence :=
  ContractionSystem.expandShapes_isEquivalence _ _ _ _ _

/-- **`Θ^{m,m'}_X` is an equivalence over `R_c`** in stellar resolution (Paper I at main
e351704d, Theorem 5.15(2), STR-099), for every groupoid `X` over `R_c`. -/
theorem stellarSystem_substExpand_isEquivalence :
    (ContractionSystem.substExpand stellarSystem_typesKept stellarSystem_natural
      stellarSystem_local stellarSystem_staged
      ((stellarSystem.{u, v} Symbol).multiplicitySelection_add R m m') X).functor.IsEquivalence :=
  ContractionSystem.substExpand_isEquivalence _ _ _ _ _ X

/-- **`Θ^{m,m'}_X` keeps weights and degrees** in stellar resolution (Paper I at main e351704d,
Theorem 5.15(2), STR-099). -/
theorem stellarSystem_substExpand_keeps :
    (ContractionSystem.substExpand stellarSystem_typesKept stellarSystem_natural
      stellarSystem_local stellarSystem_staged
      ((stellarSystem.{u, v} Symbol).multiplicitySelection_add R m m') X).Keeps :=
  ContractionSystem.substExpand_keeps _ _ _ _ _ X

/-- **`Θ^{m,m'}` is natural** in stellar resolution (Paper I at main e351704d, Theorem 5.15(2),
STR-099), in every map `F : X → Y` over `R_c`. -/
theorem stellarSystem_substExpand_naturality
    {Y : ContractionSystem.GroupoidOver.{v, max u v, u, u, y, y'} (stellarSystem.{u, v} Symbol)}
    (F : ContractionSystem.MapOver X Y) :
    (GroupoidPolynomial.Extension.map (ContractionSystem.executionPolynomial stellarSystem_natural
        ((stellarSystem.{u, v} Symbol).multiplicitySelection R m'))
        (GroupoidPolynomial.Extension.map (ContractionSystem.executionPolynomial
          stellarSystem_natural ((stellarSystem.{u, v} Symbol).multiplicitySelection R m)) F)).comp
        (ContractionSystem.substExpand stellarSystem_typesKept stellarSystem_natural
          stellarSystem_local stellarSystem_staged
          ((stellarSystem.{u, v} Symbol).multiplicitySelection_add R m m') Y) =
      (ContractionSystem.substExpand stellarSystem_typesKept stellarSystem_natural
          stellarSystem_local stellarSystem_staged
          ((stellarSystem.{u, v} Symbol).multiplicitySelection_add R m m') X).comp
        (GroupoidPolynomial.Extension.map (ContractionSystem.executionPolynomial
          stellarSystem_natural ((stellarSystem.{u, v} Symbol).multiplicitySelection R (m + m')))
          F) :=
  ContractionSystem.substExpand_naturality _ _ _ _ _ X F

/-- **Under the representations, `Θ^{m,m'}_X` is expansion** in stellar resolution (Paper I at
main e351704d, Theorem 5.15(2), STR-099):
`Φ^{m+m'}_X ∘ Θ^{m,m'}_X = Expand ∘ Φ^{m'}_{Int_{m,R}(X)} ∘ P_{m'}(Φ^m_X)` as maps over `R_c`. -/
theorem stellarSystem_substExpand_comp_polyExtToInt :
    (ContractionSystem.substExpand stellarSystem_typesKept stellarSystem_natural
        stellarSystem_local stellarSystem_staged
        ((stellarSystem.{u, v} Symbol).multiplicitySelection_add R m m') X).comp
        (ContractionSystem.polyExtToInt stellarSystem_natural
          ((stellarSystem.{u, v} Symbol).multiplicitySelection R (m + m')) X) =
      (GroupoidPolynomial.Extension.map (ContractionSystem.executionPolynomial
          stellarSystem_natural ((stellarSystem.{u, v} Symbol).multiplicitySelection R m'))
          (ContractionSystem.polyExtToInt stellarSystem_natural
            ((stellarSystem.{u, v} Symbol).multiplicitySelection R m) X)).comp
        ((ContractionSystem.polyExtToInt stellarSystem_natural
            ((stellarSystem.{u, v} Symbol).multiplicitySelection R m')
            (ContractionSystem.int stellarSystem_natural
              ((stellarSystem.{u, v} Symbol).multiplicitySelection R m) X)).comp
          (ContractionSystem.expandMult stellarSystem_typesKept stellarSystem_natural
            stellarSystem_local stellarSystem_staged R m m')) :=
  ContractionSystem.substExpand_comp_polyExtToInt _ _ _ _ _ X

end Contraction
