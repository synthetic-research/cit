import TranscendentalSyntax.Staging.Associativity
import TranscendentalSyntax.Staging.Locations
import TranscendentalSyntax.Sources.Tests.Orthogonality
import TranscendentalSyntax.Sources.Tests.Staging

/-!
# The trefoil property and the adjunction

Take three programmes `Φ₁`, `Φ₂` and `Φ₃`, and their two bracketings
(`Staging/Associativity.lean`): the right one executes `Φ₂` and `Φ₃` first and keeps `Φ₁`; the
left one executes `Φ₁` and `Φ₂` first and keeps `Φ₃`. Testing `Φ₁` against the execution of `Φ₂`
and `Φ₃` observes the staged execution of the right bracketing, and testing the execution of `Φ₁`
and `Φ₂` against `Φ₃` observes that of the left one. So the tests agree when the staged executions
do.

* **The trefoil property**, `Φ₁ ⊥ Ex(Φ₂ ⊎ Φ₃)` exactly when `Ex(Φ₁ ⊎ Φ₂) ⊥ Φ₃`:
  * on sets, for ⊥fin and ⊥1, whenever the staged executions of the two bracketings have the same
    resolvents, for any completion (`trefoil_finiteResolvents_of_sameResolvents`,
    `trefoil_oneResolvent_of_sameResolvents`);
  * under the conditions for both bracketings (`Staging.ConditionsHold`), on sets
    (`trefoil_finiteResolvents`, `trefoil_oneResolvent`) and on counts (`trefoil_finiteClasses`,
    `trefoil_oneClass`), with no hypothesis on classes.
* **The adjunction**, `Φ₁ ⊥ Φ₂ ⊎ Φ₃` exactly when `Ex(Φ₁ ⊎ Φ₂) ⊥ Φ₃`, under the conditions for the
  left bracketing alone: on sets (`adjunction_finiteResolvents`, `adjunction_oneResolvent`) and on
  counts (`adjunction_finiteClasses`, `adjunction_oneClass`), with no hypothesis on classes.
* **Located linear triples.** When the union of the three programmes is located linear on `A`
  (`LocatedLinear`, `Staging/Locations.lean`), with every stage on `A`, the conditions hold
  for both bracketings. So the trefoil property holds on sets and on counts, for ⊥fin and ⊥1
  (`trefoil_finiteResolvents_of_locatedLinear`, `trefoil_oneResolvent_of_locatedLinear`,
  `trefoil_finiteClasses_of_locatedLinear`, `trefoil_oneClass_of_locatedLinear`), and so does the
  adjunction (`adjunction_finiteResolvents_of_locatedLinear`,
  `adjunction_oneResolvent_of_locatedLinear`, `adjunction_finiteClasses_of_locatedLinear`,
  `adjunction_oneClass_of_locatedLinear`), with no hypothesis on classes.

The tests are those of `Sources/Tests/Orthogonality.lean`: ⊥fin and ⊥1, each on counts (`FiniteClasses`,
`OneClass`) and on sets (`FiniteResolvents`, `OneResolvent`). With every stage on the same symbols
`A`, the conditions follow from (Sep), (H2) and (Inst)
(`Staging.ConditionsHold.of_keepsEachPartner`).

Sources.
* ES2022's Theorem 5.21 (the trefoil property, p. 50) and Corollary 5.22 (the adjunction, p. 51),
  in the form the old library states them: `Φf ⊥ Ex(Φa ⊎ Φb) ↔ Ex(Φf ⊎ Φa) ⊥ Φb` and
  `Φf ⊥ Φa ⊎ Φb ↔ Ex(Φf ⊎ Φa) ⊥ Φb`. ES2022's premise is not used here. Eng's thesis, §65.4: "This
  trefoil property is often the consequence of associativity of binary execution which itself
  comes from confluence. Both only hold under some conditions as explained above", as the paper
  quotes it in its section on the audit.
* Item F30 of the paper's appendix on Lean declarations: the old library's trefoil property for
  colour-separated linear pairs, `Locations.LinearPair.trefoil_orthogonalFin` (⊥fin on sets),
  `Locations.LinearPair.trefoil_orthogonalOne` (⊥1 on sets) and
  `Locations.LinearPair.trefoil_orthogonalFinClasses` (⊥fin on counts), and its adjunction,
  `Locations.LinearPair.adjunction_orthogonalFin`, `Locations.LinearPair.adjunction_orthogonalOne`
  and `Locations.LinearPair.adjunction_orthogonalFinClasses`. Their hypothesis,
  `Locations.LinearPair` on the union, is `LocatedLinear` here, which the theorems named
  `_of_locatedLinear` take; the others take the conditions it gives. ⊥1 on counts is not among the
  old results.
-/

namespace TranscendentalSyntax

universe u₁ u₂ u₃ v

namespace Orthogonal

variable {Symbol : Type v} [DecidableEq Symbol] {ι₁ : Type u₁} {ι₂ : Type u₂} {ι₃ : Type u₃}
  {Φ₁ : ι₁ → Clause Symbol} {Φ₂ : ι₂ → Clause Symbol} {Φ₃ : ι₃ → Clause Symbol}
  {A A' C : Symbol → Prop}

/-! ### The trefoil property -/

section Trefoil

variable {c₁ c : Completion}

/-- **The trefoil property for ⊥fin on sets, from associativity on sets.** For any completions: if
the staged executions of the two bracketings have the same resolvents, `Φ₁` passes ⊥fin on sets
against the execution of `Φ₂` and `Φ₃` exactly when the execution of `Φ₁` and `Φ₂` passes it
against `Φ₃`. -/
theorem trefoil_finiteResolvents_of_sameResolvents
    (h : Execution.SameResolvents
      (Staging.staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A c₁)) C c
      (Staging.staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A' c₁)) C c) :
    FiniteResolvents Φ₁ (Execution.resolvent (Sum.elim Φ₂ Φ₃) A c₁) C c ↔
      FiniteResolvents (Execution.resolvent (Sum.elim Φ₁ Φ₂) A' c₁) Φ₃ C c :=
  h.finiteResolvents_iff.trans finiteResolvents_comm

/-- **The trefoil property for ⊥1 on sets, from associativity on sets.** -/
theorem trefoil_oneResolvent_of_sameResolvents
    (h : Execution.SameResolvents
      (Staging.staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A c₁)) C c
      (Staging.staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A' c₁)) C c) :
    OneResolvent Φ₁ (Execution.resolvent (Sum.elim Φ₂ Φ₃) A c₁) C c ↔
      OneResolvent (Execution.resolvent (Sum.elim Φ₁ Φ₂) A' c₁) Φ₃ C c :=
  h.oneResolvent_iff.trans oneResolvent_comm

end Trefoil

section Maximal

/-- **The trefoil property for ⊥fin on sets**, under the conditions for both bracketings. -/
theorem trefoil_finiteResolvents (hR : Staging.ConditionsHold Φ₁ (Sum.elim Φ₂ Φ₃) A C)
    (hL : Staging.ConditionsHold Φ₃ (Sum.elim Φ₁ Φ₂) A' C) :
    FiniteResolvents Φ₁ (Execution.resolvent (Sum.elim Φ₂ Φ₃) A .maximal) C .maximal ↔
      FiniteResolvents (Execution.resolvent (Sum.elim Φ₁ Φ₂) A' .maximal) Φ₃ C .maximal :=
  trefoil_finiteResolvents_of_sameResolvents (Staging.sameResolvents_bracketings hR hL)

/-- **The trefoil property for ⊥1 on sets**, under the conditions for both bracketings. -/
theorem trefoil_oneResolvent (hR : Staging.ConditionsHold Φ₁ (Sum.elim Φ₂ Φ₃) A C)
    (hL : Staging.ConditionsHold Φ₃ (Sum.elim Φ₁ Φ₂) A' C) :
    OneResolvent Φ₁ (Execution.resolvent (Sum.elim Φ₂ Φ₃) A .maximal) C .maximal ↔
      OneResolvent (Execution.resolvent (Sum.elim Φ₁ Φ₂) A' .maximal) Φ₃ C .maximal :=
  trefoil_oneResolvent_of_sameResolvents (Staging.sameResolvents_bracketings hR hL)

/-- **The trefoil property for ⊥fin on counts**, under the conditions for both bracketings, with no
hypothesis on classes. -/
theorem trefoil_finiteClasses (hR : Staging.ConditionsHold Φ₁ (Sum.elim Φ₂ Φ₃) A C)
    (hL : Staging.ConditionsHold Φ₃ (Sum.elim Φ₁ Φ₂) A' C) :
    FiniteClasses Φ₁ (Execution.resolvent (Sum.elim Φ₂ Φ₃) A .maximal) C .maximal ↔
      FiniteClasses (Execution.resolvent (Sum.elim Φ₁ Φ₂) A' .maximal) Φ₃ C .maximal :=
  (Staging.finiteClasses_bracketings_iff hR hL).trans finiteClasses_comm

/-- **The trefoil property for ⊥1 on counts**, under the conditions for both bracketings, with no
hypothesis on classes. -/
theorem trefoil_oneClass (hR : Staging.ConditionsHold Φ₁ (Sum.elim Φ₂ Φ₃) A C)
    (hL : Staging.ConditionsHold Φ₃ (Sum.elim Φ₁ Φ₂) A' C) :
    OneClass Φ₁ (Execution.resolvent (Sum.elim Φ₂ Φ₃) A .maximal) C .maximal ↔
      OneClass (Execution.resolvent (Sum.elim Φ₁ Φ₂) A' .maximal) Φ₃ C .maximal :=
  (Staging.oneClass_bracketings_iff hR hL).trans oneClass_comm

/-! ### The adjunction -/

/-- **The adjunction for ⊥fin on sets**, under the conditions for the left bracketing: `Φ₁` passes
⊥fin on sets against `Φ₂` and `Φ₃` together exactly when the execution of `Φ₁` and `Φ₂` passes it
against `Φ₃`. -/
theorem adjunction_finiteResolvents (hL : Staging.ConditionsHold Φ₃ (Sum.elim Φ₁ Φ₂) A' C) :
    FiniteResolvents Φ₁ (Sum.elim Φ₂ Φ₃) C .maximal ↔
      FiniteResolvents (Execution.resolvent (Sum.elim Φ₁ Φ₂) A' .maximal) Φ₃ C .maximal :=
  (Staging.sameCounts_unions Φ₁ Φ₂ Φ₃ C .maximal).sameResolvents.finiteResolvents_iff.trans
    (hL.sameResolvents.symm.finiteResolvents_iff.trans finiteResolvents_comm)

/-- **The adjunction for ⊥1 on sets**, under the conditions for the left bracketing. -/
theorem adjunction_oneResolvent (hL : Staging.ConditionsHold Φ₃ (Sum.elim Φ₁ Φ₂) A' C) :
    OneResolvent Φ₁ (Sum.elim Φ₂ Φ₃) C .maximal ↔
      OneResolvent (Execution.resolvent (Sum.elim Φ₁ Φ₂) A' .maximal) Φ₃ C .maximal :=
  (Staging.sameCounts_unions Φ₁ Φ₂ Φ₃ C .maximal).sameResolvents.oneResolvent_iff.trans
    (hL.sameResolvents.symm.oneResolvent_iff.trans oneResolvent_comm)

/-- **The adjunction for ⊥fin on counts**, under the conditions for the left bracketing, with no
hypothesis on classes. -/
theorem adjunction_finiteClasses (hL : Staging.ConditionsHold Φ₃ (Sum.elim Φ₁ Φ₂) A' C) :
    FiniteClasses Φ₁ (Sum.elim Φ₂ Φ₃) C .maximal ↔
      FiniteClasses (Execution.resolvent (Sum.elim Φ₁ Φ₂) A' .maximal) Φ₃ C .maximal :=
  (Staging.sameCounts_unions Φ₁ Φ₂ Φ₃ C .maximal).finiteClasses_iff.trans
    (hL.finiteClasses_iff.symm.trans finiteClasses_comm)

/-- **The adjunction for ⊥1 on counts**, under the conditions for the left bracketing, with no
hypothesis on classes. -/
theorem adjunction_oneClass (hL : Staging.ConditionsHold Φ₃ (Sum.elim Φ₁ Φ₂) A' C) :
    OneClass Φ₁ (Sum.elim Φ₂ Φ₃) C .maximal ↔
      OneClass (Execution.resolvent (Sum.elim Φ₁ Φ₂) A' .maximal) Φ₃ C .maximal :=
  (Staging.sameCounts_unions Φ₁ Φ₂ Φ₃ C .maximal).oneClass_iff.trans
    (hL.oneClass_iff.symm.trans oneClass_comm)

end Maximal

/-! ### Item F30: located linear triples -/

section LocatedLinear

variable {L : Locations Symbol}

/-- **Item F30, the trefoil property for ⊥fin on sets**, for three programmes whose union is
located linear on `A`, with every stage on `A`. -/
theorem trefoil_finiteResolvents_of_locatedLinear
    (h : LocatedLinear L (Staging.direct Φ₁ (Sum.elim Φ₂ Φ₃)) A) :
    FiniteResolvents Φ₁ (Execution.resolvent (Sum.elim Φ₂ Φ₃) A .maximal) A .maximal ↔
      FiniteResolvents (Execution.resolvent (Sum.elim Φ₁ Φ₂) A .maximal) Φ₃ A .maximal :=
  trefoil_finiteResolvents h.conditionsHold h.bracketing.conditionsHold

/-- **Item F30, the trefoil property for ⊥1 on sets.** -/
theorem trefoil_oneResolvent_of_locatedLinear
    (h : LocatedLinear L (Staging.direct Φ₁ (Sum.elim Φ₂ Φ₃)) A) :
    OneResolvent Φ₁ (Execution.resolvent (Sum.elim Φ₂ Φ₃) A .maximal) A .maximal ↔
      OneResolvent (Execution.resolvent (Sum.elim Φ₁ Φ₂) A .maximal) Φ₃ A .maximal :=
  trefoil_oneResolvent h.conditionsHold h.bracketing.conditionsHold

/-- **Item F30, the trefoil property for ⊥fin on counts**, with no hypothesis on classes. -/
theorem trefoil_finiteClasses_of_locatedLinear
    (h : LocatedLinear L (Staging.direct Φ₁ (Sum.elim Φ₂ Φ₃)) A) :
    FiniteClasses Φ₁ (Execution.resolvent (Sum.elim Φ₂ Φ₃) A .maximal) A .maximal ↔
      FiniteClasses (Execution.resolvent (Sum.elim Φ₁ Φ₂) A .maximal) Φ₃ A .maximal :=
  trefoil_finiteClasses h.conditionsHold h.bracketing.conditionsHold

/-- **The trefoil property for ⊥1 on counts**, with no hypothesis on classes; not among the old
results. -/
theorem trefoil_oneClass_of_locatedLinear
    (h : LocatedLinear L (Staging.direct Φ₁ (Sum.elim Φ₂ Φ₃)) A) :
    OneClass Φ₁ (Execution.resolvent (Sum.elim Φ₂ Φ₃) A .maximal) A .maximal ↔
      OneClass (Execution.resolvent (Sum.elim Φ₁ Φ₂) A .maximal) Φ₃ A .maximal :=
  trefoil_oneClass h.conditionsHold h.bracketing.conditionsHold

/-- **Item F30, the adjunction for ⊥fin on sets**, for three programmes whose union is located
linear on `A`, with every stage on `A`. -/
theorem adjunction_finiteResolvents_of_locatedLinear
    (h : LocatedLinear L (Staging.direct Φ₁ (Sum.elim Φ₂ Φ₃)) A) :
    FiniteResolvents Φ₁ (Sum.elim Φ₂ Φ₃) A .maximal ↔
      FiniteResolvents (Execution.resolvent (Sum.elim Φ₁ Φ₂) A .maximal) Φ₃ A .maximal :=
  adjunction_finiteResolvents h.bracketing.conditionsHold

/-- **Item F30, the adjunction for ⊥1 on sets.** -/
theorem adjunction_oneResolvent_of_locatedLinear
    (h : LocatedLinear L (Staging.direct Φ₁ (Sum.elim Φ₂ Φ₃)) A) :
    OneResolvent Φ₁ (Sum.elim Φ₂ Φ₃) A .maximal ↔
      OneResolvent (Execution.resolvent (Sum.elim Φ₁ Φ₂) A .maximal) Φ₃ A .maximal :=
  adjunction_oneResolvent h.bracketing.conditionsHold

/-- **Item F30, the adjunction for ⊥fin on counts**, with no hypothesis on classes. -/
theorem adjunction_finiteClasses_of_locatedLinear
    (h : LocatedLinear L (Staging.direct Φ₁ (Sum.elim Φ₂ Φ₃)) A) :
    FiniteClasses Φ₁ (Sum.elim Φ₂ Φ₃) A .maximal ↔
      FiniteClasses (Execution.resolvent (Sum.elim Φ₁ Φ₂) A .maximal) Φ₃ A .maximal :=
  adjunction_finiteClasses h.bracketing.conditionsHold

/-- **The adjunction for ⊥1 on counts**, with no hypothesis on classes; not among the old
results. -/
theorem adjunction_oneClass_of_locatedLinear
    (h : LocatedLinear L (Staging.direct Φ₁ (Sum.elim Φ₂ Φ₃)) A) :
    OneClass Φ₁ (Sum.elim Φ₂ Φ₃) A .maximal ↔
      OneClass (Execution.resolvent (Sum.elim Φ₁ Φ₂) A .maximal) Φ₃ A .maximal :=
  adjunction_oneClass h.bracketing.conditionsHold

end LocatedLinear

end Orthogonal

end TranscendentalSyntax
