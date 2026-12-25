import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Interfaces
import TranscendentalSyntaxMathlib.Types.IntervalMonoidal

/-!
# Types over Paper III's Prog form star-autonomous categories

Paper III (Logic) at main 0e8f3800, Proposition 4.10(4) (LOG-037) and Theorem 4.11(3)
(LOG-038), for the paper's own `Prog`: `InterfaceProg Sym`, the interfaces in an infinite set
`Sym` of symbols, compact closed by Theorem 2.8 (`InterfaceProg.compactClosed`) and monoidal
closed by its left duals (`InterfaceProg.monoidalClosed`). Its unit `I = ∅` is dualising
(`InterfaceProg.isDualising_unit`), as in every braided category closed by its left duals
(`Contraction.Logic.isDualising_unit_of_leftRigid`). So, at every focus on its scalars, the
theorems of `Types/` give star-autonomous categories of slack, interval and tight types
(`InterfaceProg.slackStarAutonomous`, `InterfaceProg.intervalStarAutonomous`,
`InterfaceProg.tightStarAutonomous`), with the structure of Proposition 4.10(4)
(`Contraction.Logic.SlackType.starAutonomy`) and Theorem 4.11(3)
(`Contraction.Logic.SlackType.intervalStarAutonomy`); `InterfaceProg.starAutonomy` collects
them.
-/

namespace Contraction.AtOne

open CategoryTheory MonoidalCategory Contraction.Logic Contraction.Logic.SlackType

universe u

namespace InterfaceProg

variable {Sym : Type u} [Infinite Sym]

/-- The unit `I = ∅` of Paper III's `Prog` is dualising: for every interface `R`, the canonical
map `R ⟶ (R ⊸ I) ⊸ I` is an isomorphism. -/
theorem isDualising_unit : IsDualising (𝟙_ (InterfaceProg Sym)) :=
  isDualising_unit_of_leftRigid

variable (q : Focus (𝟙_ (InterfaceProg Sym)) (𝟙_ (InterfaceProg Sym)))

/-- **Proposition 4.10(4)** for Paper III's `Prog`: slack types form a star-autonomous category,
with the dualising object `⊥s`. -/
noncomputable instance slackStarAutonomous : StarAutonomous (SlackType q) :=
  SlackType.starAutonomous isDualising_unit

/-- **Theorem 4.11(3)** for Paper III's `Prog`: interval types form a star-autonomous category,
with the dualising object `⊥`. -/
noncomputable instance intervalStarAutonomous : StarAutonomous (IntervalType q) :=
  IntervalMonoidal.starAutonomous _ (isTight_le_isInterval _ isTight_parUnit) isDualising_unit

/-- **Theorem 4.11(3)** for Paper III's `Prog`: tight types form a star-autonomous category, with
the dualising object `⊥`. -/
noncomputable instance tightStarAutonomous : StarAutonomous (TightType q) :=
  IntervalMonoidal.starAutonomous _ isTight_parUnit isDualising_unit

/-- **Proposition 4.10(4)** and **Theorem 4.11(3)** (Paper III at main 0e8f3800, LOG-037 and
LOG-038) for Paper III's `Prog`, at every focus on its scalars: `⊥s` is dualising for slack
types, and `⊥` for interval and tight types; the rest of both statements is
`Contraction.Logic.SlackType.starAutonomy` and `Contraction.Logic.SlackType.intervalStarAutonomy`
at `isDualising_unit`. -/
theorem starAutonomy :
    IsDualising (slackParUnit q) ∧
      IsDualising (⟨parUnit q, isTight_le_isInterval _ isTight_parUnit⟩ : IntervalType q) ∧
      IsDualising (⟨parUnit q, isTight_parUnit⟩ : TightType q) :=
  ⟨(SlackType.starAutonomy isDualising_unit).1, (intervalStarAutonomy isDualising_unit).1,
    (intervalStarAutonomy isDualising_unit).2.1⟩

end InterfaceProg

end Contraction.AtOne
