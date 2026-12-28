import TranscendentalSyntax.Terms.Term

/-!
# The symbols of a term

The symbols of a term, from left to right (`symbols`), and the term with every occurrence of a
symbol replaced by a term (`replaceSymbol`). Renaming the variables of a term keeps its symbols
(`symbols_subst_var`). Replacing a symbol that a term avoids commutes with substituting into the
term (`replaceSymbol_subst`), and replacing a symbol by a variable leaves no occurrence of it
(`not_mem_symbols_replaceSymbol`).

These declarations keep the namespace `GroundBasis` of the module `symbols` comes from,
`Ground/Basis.lean`, until the names of the library are revised. The others come from the package
`transcendental-syntax-mathlib`, where `Width/WordStates.lean` had `replaceSymbol` and its two
lemmas, and `Lists/ConfigurationAlgebra/FiniteUniverse.lean` had `symbols_subst_var`, as
`Term.constants_subst_var`, and copies of `symbols`, `replaceSymbol` and `replaceSymbol_subst`, as
`Term.constants`, `Term.replaceConstant` and `Term.replaceConstant_subst`.
-/

namespace TranscendentalSyntax
namespace GroundBasis

universe v

variable {Symbol : Type v}

/-- The symbols of a term: the symbols `a` of its subterms `.symbol a`, from left to right. -/
def symbols : Term Symbol → List Symbol
  | .var _ => []
  | .symbol a => [a]
  | .pair a b => symbols a ++ symbols b

/-- Renaming the variables of a term keeps its symbols. -/
theorem symbols_subst_var (f : Nat → Nat) :
    ∀ t : Term Symbol, symbols (t.subst fun x => .var (f x)) = symbols t
  | .var _ => rfl
  | .symbol _ => rfl
  | .pair t t' => by
    rw [Term.subst_pair, symbols, symbols, symbols_subst_var f t, symbols_subst_var f t']

variable [DecidableEq Symbol]

/-- The term with every occurrence of the symbol `s` replaced by the term `t`. -/
def replaceSymbol (s : Symbol) (t : Term Symbol) : Term Symbol → Term Symbol
  | .var x => .var x
  | .symbol a => if a = s then t else .symbol a
  | .pair a b => .pair (replaceSymbol s t a) (replaceSymbol s t b)

/-- Replacing a symbol that a term avoids commutes with substituting into the term. -/
theorem replaceSymbol_subst (s : Symbol) (t : Term Symbol) (ρ : Nat → Term Symbol) :
    ∀ r : Term Symbol, s ∉ symbols r →
      replaceSymbol s t (r.subst ρ) = r.subst fun x => replaceSymbol s t (ρ x)
  | .var _, _ => rfl
  | .symbol a, h => by
    have ha : a ≠ s := fun e => h (by simp [symbols, e])
    simp [replaceSymbol, ha]
  | .pair a b, h => by
    simp only [symbols, List.mem_append, not_or] at h
    simp only [Term.subst_pair, replaceSymbol]
    rw [replaceSymbol_subst s t ρ a h.1, replaceSymbol_subst s t ρ b h.2]

/-- Replacing a symbol by a variable leaves no occurrence of the symbol. -/
theorem not_mem_symbols_replaceSymbol (s : Symbol) (x : Nat) :
    ∀ r : Term Symbol, s ∉ symbols (replaceSymbol s (.var x) r)
  | .var _ => by simp [replaceSymbol, symbols]
  | .symbol a => by
    by_cases h : a = s
    · simp [replaceSymbol, h, symbols]
    · simp only [replaceSymbol, h, ite_false, symbols, List.mem_singleton]
      exact fun e => h e.symm
  | .pair a b => by
    simp only [replaceSymbol, symbols, List.mem_append, not_or]
    exact ⟨not_mem_symbols_replaceSymbol s x a, not_mem_symbols_replaceSymbol s x b⟩

end GroundBasis
end TranscendentalSyntax
