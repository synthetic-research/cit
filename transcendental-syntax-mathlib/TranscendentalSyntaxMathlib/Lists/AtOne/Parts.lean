import TranscendentalSyntaxMathlib.Lists.AtOne.Staging

/-!
# Independent parts at 1

Paper III at 964c2c6a, Lemma 2.6 (LOG-006), rule (X3) at 1, *independent parts*:
`(σ + τ)_{R ∪ S} = σ_R + τ_S` when `R ∩ S = ∅`, `σ` has no literal on `S` and `τ` none on `R`.
The proof here needs no condition on `R ∩ S`.

* **Inert parts** (`Series.execution_add_inert`): `(τ + α)_S = τ_S + α` when `α` has no literal
  on `S`. This is staging (`Series.execution_staging`) with `R := S` and `S := ∅`, followed by
  `σ_∅ = σ` (`Series.execution_empty`).
* **Independent parts** (`Series.execution_independent`). By staging,
  `(σ + τ)_{R ∪ S} = (σ_R + τ)_S`. The literals of `σ_R` are literals of `σ`
  (`Series.NoLiteralOn.execution`), so `σ_R` has no literal on `S` and is inert there.
-/

namespace Contraction.AtOne

open TranscendentalSyntax

universe u

namespace Series

variable {Symbol : Type u} [DecidableEq Symbol]

/-- **Inert parts**: a part with no literal on `S` passes through execution on `S`. -/
theorem execution_add_inert (τ α : Series Symbol) {S : Set Symbol} (hα : α.NoLiteralOn S) :
    (τ + α).execution S = τ.execution S + α := by
  have h := execution_staging τ α (S := ∅) hα
  rw [execution_empty, Set.union_empty] at h
  exact h.symm

/-- **Independent parts** (Paper III at 964c2c6a, Lemma 2.6 (LOG-006), rule (X3) at 1):
`(σ + τ)_{R ∪ S} = σ_R + τ_S` when `σ` has no literal on `S` and `τ` none on `R`. The paper's
condition `R ∩ S = ∅` is not needed. -/
theorem execution_independent (σ τ : Series Symbol) {R S : Set Symbol} (hσ : σ.NoLiteralOn S)
    (hτ : τ.NoLiteralOn R) :
    (σ + τ).execution (R ∪ S) = σ.execution R + τ.execution S := by
  rw [← execution_staging σ τ hτ, add_comm (σ.execution R) τ,
    execution_add_inert τ _ (hσ.execution R), add_comm]

end Series

end Contraction.AtOne
