import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Interfaces
import TranscendentalSyntaxMathlib.Types.IntervalMonoidal

/-!
# Types over Paper III's Cfg form star-autonomous categories

Paper III (Logic) at main 556a49f3, Proposition 8.15(1) (LOG-455) and Lemma 8.16(6) (LOG-456),
for the slack, interval and tight types on the objects of `Kar(Cfg)` that are interfaces: those
over the paper's own `Cfg`, `InterfaceCfg Sym`, the interfaces in an infinite set `Sym` of
symbols, compact closed by Theorem 8.3(1) (`InterfaceCfg.rigidCategory`) and monoidal closed by
its left duals (`InterfaceCfg.monoidalClosed`). Its unit `I = ∅` is dualising
(`InterfaceCfg.isDualising_unit`), as in every braided category closed by its left duals
(`Contraction.Logic.isDualising_unit_of_leftRigid`). So, at every focus on its scalars, the
theorems of `Types/` give star-autonomous categories of slack, interval and tight types
(`InterfaceCfg.slackStarAutonomous`, `InterfaceCfg.intervalStarAutonomous`,
`InterfaceCfg.tightStarAutonomous`), with the structure of Proposition 4.10(4)
(`Contraction.Logic.SlackType.starAutonomy`: the forgetful functor is strict monoidal and
braided, and carries the internal hom and the evaluation to those of `Cfg`) and of Theorem 4.11(3)
(`Contraction.Logic.SlackType.intervalStarAutonomy`); `InterfaceCfg.starAutonomy` collects the
dualising objects.
The forgetful functor is faithful (`Contraction.Logic.SlackType.forget`, a map is its morphism).
This is `Lists/AtOne/Logic/ProgStarAutonomy.lean` with `Cfg` in place of `Prog`.

The same holds for the slack types over Cfg of the calculus (`CalculusCfg Sym`, equivalent to
`InterfaceCfg Sym` by `InterfaceCfg.equivalence`), compact closed as every Prog is, and closed by
its left duals (`CalculusCfg.monoidalClosed`, `CalculusCfg.isDualising_unit`,
`CalculusCfg.slackStarAutonomous`): the types of unit-free multiplicative formulas of
`Lists/AtOne/Cfg/Logic/SlackTypes.lean` are objects of that category.
-/

namespace Contraction.AtOne

open CategoryTheory MonoidalCategory Contraction.Logic Contraction.Logic.SlackType

universe u

namespace InterfaceCfg

variable {Sym : Type u} [Infinite Sym]

/-- The unit `I = ∅` of Paper III's `Cfg` is dualising: for every interface `R`, the canonical
map `R ⟶ (R ⊸ I) ⊸ I` is an isomorphism. -/
theorem isDualising_unit : IsDualising (𝟙_ (InterfaceCfg Sym)) :=
  isDualising_unit_of_leftRigid

variable (q : Focus (𝟙_ (InterfaceCfg Sym)) (𝟙_ (InterfaceCfg Sym)))

/-- **Proposition 8.15(1)** for the slack types on interfaces: slack types over Paper III's
`Cfg` form a star-autonomous category, with the dualising object `⊥s`. -/
noncomputable instance slackStarAutonomous : StarAutonomous (SlackType q) :=
  SlackType.starAutonomous isDualising_unit

/-- **Lemma 8.16(6)** for the interval types on interfaces: interval types over Paper III's
`Cfg` form a star-autonomous category, with the dualising object `⊥`. -/
noncomputable instance intervalStarAutonomous : StarAutonomous (IntervalType q) :=
  IntervalMonoidal.starAutonomous _ (isTight_le_isInterval _ isTight_parUnit) isDualising_unit

/-- **Lemma 8.16(6)** for the tight types on interfaces: tight types over Paper III's `Cfg` form
a star-autonomous category, with the dualising object `⊥`. -/
noncomputable instance tightStarAutonomous : StarAutonomous (TightType q) :=
  IntervalMonoidal.starAutonomous _ isTight_parUnit isDualising_unit

/-- **Proposition 8.15(1)** and **Lemma 8.16(6)** (Paper III at main 556a49f3, LOG-455 and
LOG-456) for the types on the interfaces of Paper III's `Cfg`, at every focus on its scalars:
`⊥s` is dualising for slack types, and `⊥` for interval and tight types; the rest of both
statements is `Contraction.Logic.SlackType.starAutonomy` and
`Contraction.Logic.SlackType.intervalStarAutonomy` at `isDualising_unit`. -/
theorem starAutonomy :
    IsDualising (slackParUnit q) ∧
      IsDualising (⟨parUnit q, isTight_le_isInterval _ isTight_parUnit⟩ : IntervalType q) ∧
      IsDualising (⟨parUnit q, isTight_parUnit⟩ : TightType q) :=
  ⟨(SlackType.starAutonomy isDualising_unit).1, (intervalStarAutonomy isDualising_unit).1,
    (intervalStarAutonomy isDualising_unit).2.1⟩

end InterfaceCfg

namespace CalculusCfg

variable {Sym : Type u}

/-- **Cfg of the calculus is monoidal closed**, by the left duals that every Prog has (Paper III
at main 556a49f3, Theorem 2.8, LOG-008, step *Duality*): the internal hom from `R` to `S` is
`ᘁR ⊗ S`. The body is that of `Contraction.Logic.Prog.monoidalClosed` in
`Connections/ProgTypes.lean`; it is repeated here, as an instance, because the import boundary
does not let `Lists/AtOne/Cfg/Logic` import `Connections`. -/
noncomputable instance monoidalClosed : MonoidalClosed (CalculusCfg Sym) :=
  monoidalClosedOfLeftRigidCategory _

/-- The unit `I` of Cfg of the calculus is dualising. -/
theorem isDualising_unit : IsDualising (𝟙_ (CalculusCfg Sym)) :=
  isDualising_unit_of_leftRigid

/-- **Proposition 8.15(1)** for the slack types on the interfaces of Cfg of the calculus, the
category of the types of formulas of `Lists/AtOne/Cfg/Logic/SlackTypes.lean`
(`CalculusCfg.formulaType`): at every focus on its scalars, they form a star-autonomous category,
with the dualising object `⊥s`; the rest of the structure is
`Contraction.Logic.SlackType.starAutonomy` at `isDualising_unit`. -/
noncomputable instance slackStarAutonomous
    (q : Focus (𝟙_ (CalculusCfg Sym)) (𝟙_ (CalculusCfg Sym))) : StarAutonomous (SlackType q) :=
  SlackType.starAutonomous isDualising_unit

end CalculusCfg

end Contraction.AtOne
