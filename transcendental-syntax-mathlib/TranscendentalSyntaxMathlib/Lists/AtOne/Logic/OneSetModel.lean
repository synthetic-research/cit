import TranscendentalSyntaxMathlib.Lists.AtOne.Parts
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.UniformProofs
import TranscendentalSyntaxMathlib.UniformPoints.Formulas

/-!
# The series at 1 in one set of symbols are a model of the rules

Paper III (Logic) at main c907da17: the series at 1 over one set of symbols, with the execution of
Definition 2.5 (LOG-005), satisfy the rules of `UniformPoints/Execution.lean`. So the uniform
points of `UniformPoints/`, and the abstract theorem behind Theorem 5.84 (LOG-194), apply to them.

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
* **Words of the model** (`isScalar_iff`, `linkSeries_eq_linkingSeries`): its scalars are the
  series without literals, and the series of a linking is `linkingSeries`, the sum of its wires.

Package declarations used: `Configuration.free_iff_heads` (from `Lists/AtOne/Series.lean`);
`Series.single_apply_ne_zero_iff` (from `Lists/AtOne/Identity.lean`);
`Series.execution_noLiteralOn`, `Series.heads_execution` (from `Lists/AtOne/Support.lean`);
`Series.execution_empty`, `Series.execution_staging` (from `Lists/AtOne/Staging.lean`);
`Series.execution_independent` (from `Lists/AtOne/Parts.lean`); `pairWire`, `heads_pairWire`,
`linkingSeries` (from `Lists/AtOne/Logic/UniformProofs.lean`); `UniformPoints.OneSetExecution`,
`UniformPoints.IsScalar` (from `UniformPoints/Execution.lean`); `UniformPoints.linkSeries` (from
`UniformPoints/Formulas.lean`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax (Sign)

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

end Contraction.AtOne
