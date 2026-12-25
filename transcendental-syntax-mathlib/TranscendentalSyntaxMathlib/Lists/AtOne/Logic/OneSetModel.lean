import TranscendentalSyntaxMathlib.Lists.AtOne.Identity
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.BlockTests
import TranscendentalSyntaxMathlib.UniformPoints.Formulas

/-!
# The series at 1 in one set of symbols are a model of the rules

Paper III (Logic) at main c907da17: the series at 1 over one set of symbols, with the execution of
Definition 2.5 (LOG-005), satisfy the rules of `UniformPoints/Execution.lean`. So the uniform
points of `UniformPoints/`, Lemma 5.3 (LOG-048) for tight types (read at 1 in
`Lists/AtOne/Logic/UniformProofs.lean`) and the abstract theorem behind Theorem 5.84 (LOG-194)
apply to them.

* **Linkings and their series** (`pairWire`, `linkingSeries`, `heads_pairWire`), from Paper III at
  main 1bc4e5e9, Section 5, the paragraph "Formulas and proofs": the wire `[i^+(y), j^-(y)]` of a
  pair `(i, j)` of a leaf `α` and a leaf `α*`, and the sum of the wires of the pairs of a linking.
* **Literals** (`Series.HasLiteral`, `Series.noLiteralOn_iff`): a series has a literal with the
  symbol `a` and the sign `s` when one of its clauses, the configurations of nonzero weight, has
  the head `(s, a)`. It has no literal on `R`, in the sense of `Series.NoLiteralOn`, exactly when
  it has no literal with a symbol in `R`.
* **The model** (`instOneSetExecution`): the wire `[a^+(y), b^-(y)]` is the series of the clause
  `pairWire (a, b)` with the weight `1`, and execution is `Series.execution`. The rules are
  support, from the step *Composition* of the proof of Theorem 2.8 (LOG-008)
  (`Series.execution_noLiteralOn`, `Series.heads_execution`), staging (X2)
  (`Series.execution_empty`, `Series.execution_staging`) and independent parts (X3)
  (`Series.execution_independent`) of Lemma 2.6 (LOG-006), all proved at 1.
* **Words of the model** (`isScalar_iff`, `linkSeries_eq_linkingSeries`,
  `uniformPoints_liesOn_iff`, `uniformPoints_polarOn_eq`, `uniformPoints_closureOn_eq`): its
  scalars are the series without literals, the series of a linking is `linkingSeries`, the sum of
  its wires, and its series on an interface, its polars and its closures are those of
  `InterfacePolars`.
* **Generators on their leaves** (`leafInterpretation`, `type_leafInterpretation`,
  `points_leafInterpretation`, `tests_leafInterpretation`): generators `V a` at each leaf `a`, on
  the interface `{a}` with its sign, give an interpretation by tight types of
  `UniformPoints/Formulas.lean`, with the points `cl(V a)` and the tests `pol(V a)` at the leaf
  `a`; its types are those that `Formula.type` (in `BlockTests`) builds from the generators.

Package declarations used: `Configuration.free_iff_heads`, `Configuration.heads_mk`, `listHeads`
(from `Lists/AtOne/Series.lean`); `Series.single_apply_ne_zero_iff` (from
`Lists/AtOne/Identity.lean`); `Series.execution_noLiteralOn`, `Series.heads_execution` (from
`Lists/AtOne/Support.lean`); `Series.execution_empty`, `Series.execution_staging` (from
`Lists/AtOne/Staging.lean`); `Series.execution_independent` (from `Lists/AtOne/Parts.lean`);
`signedOn`, `flipSigns`, `polarOn`, `closureOn`, `polarOn_closureOn` (from `InterfacePolars`);
`Formula.type`, `Formula.points`, `Formula.tests` (from `BlockTests`);
`UniformPoints.OneSetExecution`, `UniformPoints.IsScalar`, `UniformPoints.LiesOn`,
`UniformPoints.flipSigns` (from `UniformPoints/Execution.lean`); `UniformPoints.polarOn`,
`UniformPoints.closureOn`, `UniformPoints.IsTight` (from `UniformPoints/Polars.lean`);
`UniformPoints.linkSeries`, `UniformPoints.Interpretation`, `UniformPoints.Interpretation.type`,
`UniformPoints.Interpretation.points`, `UniformPoints.Interpretation.tests` (from
`UniformPoints/Formulas.lean`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets

universe u

variable {Sym : Type u}

namespace Series

/-- **A literal of a series**: `σ` has a literal with the symbol `a` and the sign `s` when one of
its clauses, a configuration of nonzero weight, has the head `(s, a)`. -/
def HasLiteral (σ : Series Sym) (a : Sym) (s : Sign) : Prop :=
  ∃ E, σ E ≠ 0 ∧ (s, a) ∈ E.heads

/-- A series has no literal on `R` exactly when none of its literals has a symbol in `R`. -/
theorem noLiteralOn_iff {σ : Series Sym} {R : Set Sym} :
    σ.NoLiteralOn R ↔ ∀ a ∈ R, ∀ s, ¬σ.HasLiteral a s := by
  constructor
  · rintro h a ha s ⟨E, hE, hp⟩
    exact Configuration.free_iff_heads.1 (h E hE) _ hp ha
  · intro h E hE
    rw [Configuration.free_iff_heads]
    intro p hp hpR
    exact h p.2 hpR p.1 ⟨E, hE, hp⟩

end Series

variable [DecidableEq Sym]

/-! ## Linkings and their series -/

/-- The wire of a pair `(i, j)` of a leaf `α` and a leaf `α*`: the clause `[i^+(y), j^-(y)]`. -/
def pairWire (p : Sym × Sym) : Configuration Sym :=
  Configuration.mk [.literal ⟨.pos, p.1, .var 0⟩, .literal ⟨.neg, p.2, .var 0⟩]

/-- **The series of a linking**: the sum of the wires of its pairs. -/
noncomputable def linkingSeries (L : Finset (Sym × Sym)) : Series Sym :=
  ∑ p ∈ L, Series.single (pairWire p) 1

omit [DecidableEq Sym] in
theorem heads_pairWire (p : Sym × Sym) :
    (pairWire p).heads = {(.pos, p.1), (.neg, p.2)} := by
  ext x
  simp only [pairWire, Configuration.heads_mk, listHeads, List.mem_cons, List.not_mem_nil,
    or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, rfl | rfl, hx⟩ <;> simp only [Item.head, Option.some.injEq] at hx <;> simp [← hx]
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩

/-! ## The model -/

/-- **The series at 1 in one set of symbols are a model of the rules of execution** of
`UniformPoints/Execution.lean`: the literals are those of the clauses, the wire `[a^+(y), b^-(y)]`
is the series of `pairWire (a, b)`, and execution is the execution at 1 (Paper III at main
c907da17, Definition 2.5 (LOG-005)). -/
noncomputable instance instOneSetExecution : UniformPoints.OneSetExecution Sym (Series Sym) where
  HasLiteral := Series.HasLiteral
  not_hasLiteral_zero _ _ := fun ⟨_, hE, _⟩ => hE rfl
  hasLiteral_add := by
    rintro σ τ a s ⟨E, hE, hp⟩
    by_cases hσ : σ E = 0
    · exact Or.inr ⟨E, fun hτ => hE (by simp [hσ, hτ]), hp⟩
    · exact Or.inl ⟨E, hσ, hp⟩
  wire a b := Series.single (pairWire (a, b)) 1
  hasLiteral_wire := by
    rintro a b c s ⟨E, hE, hp⟩
    rw [Series.single_apply_ne_zero_iff one_ne_zero] at hE
    subst hE
    rw [heads_pairWire] at hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
  execute R σ := σ.execution R
  hasLiteral_execute := by
    rintro R σ a s ⟨D, hD, hp⟩
    exact ⟨fun ha => Configuration.free_iff_heads.1 (Series.execution_noLiteralOn σ R D hD) _ hp ha,
      Series.heads_execution hD hp⟩
  execute_empty := Series.execution_empty
  execute_add_execute R S σ τ hτ := Series.execution_staging σ τ (Series.noLiteralOn_iff.2 hτ)
  execute_union R S σ τ _ hσ hτ :=
    Series.execution_independent σ τ (Series.noLiteralOn_iff.2 hσ) (Series.noLiteralOn_iff.2 hτ)

/-- The scalars of the model are the series without literals. -/
theorem isScalar_iff {σ : Series Sym} : UniformPoints.IsScalar σ ↔ σ.IsScalar :=
  ⟨fun h => Series.noLiteralOn_iff.2 fun a _ s => h a s,
    fun h a s => Series.noLiteralOn_iff.1 h a (Set.mem_univ a) s⟩

/-- The series of a linking in the model is `linkingSeries`, the sum of the wires of its pairs. -/
theorem linkSeries_eq_linkingSeries (L : Finset (Sym × Sym)) :
    (UniformPoints.linkSeries L : Series Sym) = linkingSeries L :=
  rfl

/-! ## Interfaces, polars and closures of the model -/

/-- A series of the model lies on the interface `R` with the signs `t` exactly when its heads are
among the signed symbols of the interface. -/
theorem uniformPoints_liesOn_iff {σ : Series Sym} {t : Sym → Sign} {R : Set Sym} :
    UniformPoints.LiesOn σ t R ↔ σ.LiesOn (signedOn t R) :=
  ⟨fun h E hE p hp => h p.2 p.1 ⟨E, hE, hp⟩, fun h _ _ ⟨E, hE, hp⟩ => h E hE hp⟩

/-- The polars of the model are those of `InterfacePolars`. -/
theorem uniformPoints_polarOn_eq (q : Series Sym → Prop) (t : Sym → Sign) (R : Set Sym)
    (U : Set (Series Sym)) : UniformPoints.polarOn q t R U = polarOn q t R U := by
  ext x
  exact and_congr uniformPoints_liesOn_iff Iff.rfl

/-- The closures of the model are those of `InterfacePolars`. -/
theorem uniformPoints_closureOn_eq (q : Series Sym → Prop) (t : Sym → Sign) (R : Set Sym)
    (U : Set (Series Sym)) : UniformPoints.closureOn q t R U = closureOn q t R U := by
  rw [UniformPoints.closureOn, uniformPoints_polarOn_eq, uniformPoints_polarOn_eq]
  rfl

/-! ## Generators on their leaves -/

/-- **The interpretation of generators on their leaves**: generators `V a` at each leaf `a`, on
the interface `{a}` with the sign `s a`, give an interpretation by tight types of
`UniformPoints/Formulas.lean`, with the points `cl(V a)` and the tests `pol(V a)` at the leaf
`a`, the types that `Formula.type` gives the leaves. -/
def leafInterpretation (q : Series Sym → Prop) (s : Sym → Sign) (V : Sym → Set (Series Sym))
    (hV : ∀ a, ∀ v ∈ V a, v.LiesOn (signedOn s {a})) : UniformPoints.Interpretation q s where
  leafPoints a := closureOn q s {a} (V a)
  leafTests a := polarOn q (flipSigns s) {a} (V a)
  isTight_leaf a := by
    refine ⟨?_, ?_⟩
    · show polarOn q (flipSigns s) {a} (V a) =
        UniformPoints.polarOn q (UniformPoints.flipSigns s) {a} (closureOn q s {a} (V a))
      rw [uniformPoints_polarOn_eq]
      exact (polarOn_closureOn (hV a)).symm
    · show closureOn q s {a} (V a) =
        UniformPoints.polarOn q s {a} (polarOn q (flipSigns s) {a} (V a))
      rw [uniformPoints_polarOn_eq]
      rfl

variable {q : Series Sym → Prop} {s : Sym → Sign} {V : Sym → Set (Series Sym)}

/-- The types of the interpretation of generators on their leaves are those of `Formula.type`. -/
theorem type_leafInterpretation (hV : ∀ a, ∀ v ∈ V a, v.LiesOn (signedOn s {a})) :
    ∀ F : Formula Sym, (leafInterpretation q s V hV).type F = F.type q s V
  | .leaf _ => rfl
  | .tensor G H => by
    rw [UniformPoints.Interpretation.type, Formula.type, type_leafInterpretation hV G,
      type_leafInterpretation hV H, uniformPoints_closureOn_eq, uniformPoints_polarOn_eq]
    rfl
  | .par G H => by
    rw [UniformPoints.Interpretation.type, Formula.type, type_leafInterpretation hV G,
      type_leafInterpretation hV H, uniformPoints_closureOn_eq, uniformPoints_polarOn_eq]
    rfl

/-- The points of the interpretation of generators on their leaves are those of
`Formula.points`. -/
theorem points_leafInterpretation (hV : ∀ a, ∀ v ∈ V a, v.LiesOn (signedOn s {a}))
    (F : Formula Sym) : (leafInterpretation q s V hV).points F = F.points q s V := by
  rw [UniformPoints.Interpretation.points, Formula.points, type_leafInterpretation]

/-- The tests of the interpretation of generators on their leaves are those of
`Formula.tests`. -/
theorem tests_leafInterpretation (hV : ∀ a, ∀ v ∈ V a, v.LiesOn (signedOn s {a}))
    (F : Formula Sym) : (leafInterpretation q s V hV).tests F = F.tests q s V := by
  rw [UniformPoints.Interpretation.tests, Formula.tests, type_leafInterpretation]

end Contraction.AtOne
