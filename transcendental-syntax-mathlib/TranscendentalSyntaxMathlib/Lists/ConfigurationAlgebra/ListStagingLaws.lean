import TranscendentalSyntaxMathlib.ContractionSystems.ModuleLawSeries
import TranscendentalSyntaxMathlib.ContractionSystems.StagingLaws
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ListContractionSystem

/-!
# The laws of staging and the exact conditions in the list model

Paper II (Algebra) at main 0e8f3800: the closing sentences of Corollary 5.9, *The laws of
staging* (ALG-049), and of Theorem 5.14, *Exact conditions* (ALG-053), for stellar resolution
without labels, the list model `listSystem k Symbol Pos` of Proposition 3.11(2) (ALG-023), over a
field of characteristic `0`, with infinitely many positions.

The list model satisfies (C1)–(C4) and (R), and its products are realised (`listSystem_axioms`),
so every "only then" holds there, on the series of its configuration algebra:

* Corollary 5.9(1): `listSystem_coefficientwise_algebraMultiplicityExpectation_eq_iff`, and the
  isomorphism of the monoid of the operators `E_{m,R}` on `Λ_L[[z]]` with
  `ℕ^{Sym_free} × {0, 1}^{Sym_cov}`, `listSystem_exists_stagingEquiv`.
* Corollary 5.9(2): `listSystem_stagingComposite_eq_iff`, the identities between composites of
  the `E_f` that hold on `Λ_L[[z]]` are those that follow from the laws of staging.
* Corollary 5.9(3): `listSystem_coefficientwise_algebraExpectation_tower_iff`.
* Theorem 5.14(1): `listSystem_coefficientwise_algebraExpectation_eq_self_iff`.
* Theorem 5.14(2): `listSystem_coefficientwise_algebraExpectation_module_law_iff`.

The package declarations used are `listSystem`, `listSystem_typesKept`, `listSystem_natural`,
`listSystem_local`, `listSystem_staged`, `listSystem_realised` and `listSystem_productsRealised`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ListContractionSystem.lean`);
`FreeSymbol`, `CoveredSymbol`, `Covering` and `Full`
(`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`); `seriesIn`,
`typedAlgebra`, `imageAlgebra` and `algebraMultiplicityExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassSeries.lean`); `algebraExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/RequiredPositionSeries.lean`);
`coefficientwise_algebraMultiplicityExpectation_eq_iff`, `stagingHom`, `StagingMonoid`,
`stagingInvariant`, `stagingEquiv_apply`, `stagingComposite`, `StagingLaw`,
`stagingComposite_eq_iff` and `coefficientwise_algebraExpectation_tower_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/StagingLaws.lean`); and
`coefficientwise_algebraExpectation_eq_self_iff` and
`coefficientwise_algebraExpectation_module_law_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/ModuleLawSeries.lean`). The core declaration used
is `Sign`.
-/

namespace Contraction

open TranscendentalSyntax PowerSeries MultiplicityOperators

universe u v

variable {k : Type*} [Field k] [CharZero k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]
  [Infinite Pos]

/-- **Corollary 5.9(1)** (Paper II at main 0e8f3800, ALG-049), for stellar resolution without
labels, with infinitely many positions: `E_{m,R} = E_{m',R}` on `Λ_L[[z]]` exactly when
`m_f = m'_f` for every `f ∈ Sym_free` and `|m|` and `|m'|` have the same symbols in `Sym_cov`. -/
theorem listSystem_coefficientwise_algebraMultiplicityExpectation_eq_iff
    {L R : Set (Option (Sign × Symbol))} {m m' : Symbol → ℕ} :
    (∀ F ∈ seriesIn ((listSystem k Symbol Pos).typedAlgebra L),
      coefficientwise ((listSystem k Symbol Pos).algebraMultiplicityExpectation R m) F =
        coefficientwise ((listSystem k Symbol Pos).algebraMultiplicityExpectation R m') F) ↔
      (∀ f, (listSystem k Symbol Pos).FreeSymbol L R f → m f = m' f) ∧
        ∀ f, (listSystem k Symbol Pos).CoveredSymbol L R f → (m f = 0 ↔ m' f = 0) :=
  (listSystem k Symbol Pos).coefficientwise_algebraMultiplicityExpectation_eq_iff
    listSystem_typesKept listSystem_natural listSystem_realised

/-- **Corollary 5.9(1), the isomorphism** (Paper II at main 0e8f3800, ALG-049), for stellar
resolution without labels, with infinitely many positions: the monoid of the operators `E_{m,R}`
on `Λ_L[[z]]` under composition is isomorphic to `ℕ^{Sym_free} × {0, 1}^{Sym_cov}`, by
`E_{m,R} ↦ ((m_f)_{f ∈ Sym_free}, (min(m_f, 1))_{f ∈ Sym_cov})`. -/
theorem listSystem_exists_stagingEquiv (L R : Set (Option (Sign × Symbol))) :
    ∃ e : MonoidHom.mrange ((listSystem k Symbol Pos).stagingHom listSystem_typesKept
        listSystem_natural listSystem_staged L R) ≃* (listSystem k Symbol Pos).StagingMonoid L R,
      ∀ m : Symbol → ℕ,
        e ⟨(listSystem k Symbol Pos).stagingHom listSystem_typesKept listSystem_natural
            listSystem_staged L R (Multiplicative.ofAdd m),
          MonoidHom.mem_mrange.2 ⟨Multiplicative.ofAdd m, rfl⟩⟩ =
        (listSystem k Symbol Pos).stagingInvariant L R (Multiplicative.ofAdd m) :=
  ⟨_, (listSystem k Symbol Pos).stagingEquiv_apply listSystem_typesKept listSystem_natural
    listSystem_staged listSystem_realised L R⟩

/-- **Corollary 5.9(2)** (Paper II at main 0e8f3800, ALG-049), for stellar resolution without
labels, with infinitely many positions: an identity between two composites of the `E_f` holds on
`Λ_L[[z]]` exactly when it follows from the laws of staging. -/
theorem listSystem_stagingComposite_eq_iff {L R : Set (Option (Sign × Symbol))}
    {w w' : FreeMonoid Symbol} :
    (listSystem k Symbol Pos).stagingComposite listSystem_typesKept L R w =
        (listSystem k Symbol Pos).stagingComposite listSystem_typesKept L R w' ↔
      conGen ((listSystem k Symbol Pos).StagingLaw L R) w w' :=
  (listSystem k Symbol Pos).stagingComposite_eq_iff listSystem_typesKept listSystem_natural
    listSystem_staged listSystem_realised

/-- **Corollary 5.9(3)** (Paper II at main 0e8f3800, ALG-049), *the tower*, for stellar resolution
without labels, with infinitely many positions: `E_{B',R} E_{B,R} = E_{B ∪ B',R}` on `Λ_L[[z]]`
exactly when `L` is in the covering regime for `B ∩ B'` and `R`. -/
theorem listSystem_coefficientwise_algebraExpectation_tower_iff
    {L R : Set (Option (Sign × Symbol))} {B B' : Set Symbol} :
    (∀ F ∈ seriesIn ((listSystem k Symbol Pos).typedAlgebra L),
      coefficientwise ((listSystem k Symbol Pos).algebraExpectation R B')
          (coefficientwise ((listSystem k Symbol Pos).algebraExpectation R B) F) =
        coefficientwise ((listSystem k Symbol Pos).algebraExpectation R (B ∪ B')) F) ↔
      (listSystem k Symbol Pos).Covering L (B ∩ B') R :=
  (listSystem k Symbol Pos).coefficientwise_algebraExpectation_tower_iff listSystem_typesKept
    listSystem_natural listSystem_staged listSystem_realised

omit [CharZero k] in
/-- **Theorem 5.14(1)** (Paper II at main 0e8f3800, ALG-053), *exact conditions, image*, for stellar
resolution without labels, with infinitely many positions: `E_{B,R}[G] = G` for every
`G ∈ (Img_{B,R} ∩ Λ_L)[[z]]` exactly when `L` is in the covering regime for `B` and `R`. -/
theorem listSystem_coefficientwise_algebraExpectation_eq_self_iff
    {L R : Set (Option (Sign × Symbol))} {B : Set Symbol} :
    (∀ G ∈ seriesIn ((listSystem k Symbol Pos).imageAlgebra R B ⊓
        (listSystem k Symbol Pos).typedAlgebra L),
      coefficientwise ((listSystem k Symbol Pos).algebraExpectation R B) G = G) ↔
      (listSystem k Symbol Pos).Covering L B R :=
  (listSystem k Symbol Pos).coefficientwise_algebraExpectation_eq_self_iff listSystem_natural
    listSystem_realised

omit [CharZero k] in
/-- **Theorem 5.14(2)** (Paper II at main 0e8f3800, ALG-053), *the module law*, for stellar
resolution without labels, with infinitely many positions: `E_{B,R}[F G] = E_{B,R}[F] G` for every
`F ∈ Λ_L[[z]]` and every `G ∈ (Img_{B,R} ∩ Λ_L)[[z]]` exactly when `L` is in the full regime for
`B` and `R`. -/
theorem listSystem_coefficientwise_algebraExpectation_module_law_iff
    {L R : Set (Option (Sign × Symbol))} {B : Set Symbol} :
    (∀ F ∈ seriesIn ((listSystem k Symbol Pos).typedAlgebra L),
      ∀ G ∈ seriesIn ((listSystem k Symbol Pos).imageAlgebra R B ⊓
        (listSystem k Symbol Pos).typedAlgebra L),
        coefficientwise ((listSystem k Symbol Pos).algebraExpectation R B) (F * G) =
          coefficientwise ((listSystem k Symbol Pos).algebraExpectation R B) F * G) ↔
      (listSystem k Symbol Pos).Full L B R :=
  (listSystem k Symbol Pos).coefficientwise_algebraExpectation_module_law_iff listSystem_typesKept
    listSystem_natural listSystem_local listSystem_productsRealised

end Contraction
