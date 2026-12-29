import TranscendentalSyntax.Sources.RankedTerms
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Finite.Basic

/-!
# Ranked terms: variables, symbols, sizes and substitution

Paper II (Algebra) at main c21fa109, Section 3.6 (*Separating instances*), takes unifiers modulo
an equational theory over the ranked terms of a ranked signature (the paragraphs before
Definition 3.41, ALG-191). The terms are the core's `RankedTerm`, ES2022's terms
(`TranscendentalSyntax/Sources/RankedTerms.lean`), whose arguments form a list; over the arity
`ar`, the ranked terms are those with `RespectsArity ar`. This module adds what the theory of
`EquationalTheories/` reads off a term:

* an induction principle with a hypothesis for every argument (`RankedTerm.induction`);
* the finite set of the variables of a term (`vars`), the set of the symbols that occur in it
  (`symbols`, finite by `finite_symbols`), and its size, the number of occurrences of symbols
  and variables in it: in function notation (`size`, `size_app`), and as Paper II prints the
  term, with the `nil` that closes the tuple of an application of two arguments or more
  (`tupleSize`, `tupleSize_app`). The paragraph before Theorem 3.43 (ALG-200) measures
  equations by the printed size;
* substitution: its composition (`subst_subst`), its dependence on the variables of the term
  only (`subst_congr`), the identity (`subst_var_self`) and the variables of an instance
  (`mem_vars_subst`, `vars_subst`); two substitutions with the same instance of a term agree
  at its variables (`eq_on_vars_of_subst_eq`), and an instance that respects arities has
  values that do at the variables of the term (`respectsArity_of_respectsArity_subst`);
* the replacement of symbols by variables (`replace`), which keeps arities
  (`respectsArity_replace`) and commutes with substitution into a term in which no replaced
  symbol occurs (`replace_subst`). The proof of Lemma A.10 (ALG-197) replaces fresh constants by
  variables in this way.

Uses, from the core (`Sources/RankedTerms.lean`): `RankedTerm` with `var`, `app`, `app.injEq`
and its recursor `rec`, `subst` with `subst_app`, and `RespectsArity` with
`respectsArityList_iff`.

From Mathlib, the main notions only: `Finset`, `Finset.biUnion` and `Set.Finite`.
-/

namespace TranscendentalSyntax
namespace RankedTerm

universe u
variable {Symbol : Type u}

/-! ## Induction -/

/-- Induction on ranked terms, with the hypothesis for every argument of an application. -/
@[elab_as_elim]
theorem induction {motive : RankedTerm Symbol → Prop} (var : ∀ x, motive (.var x))
    (app : ∀ f ts, (∀ t ∈ ts, motive t) → motive (.app f ts)) : ∀ t, motive t :=
  fun t => RankedTerm.rec (motive_1 := motive) (motive_2 := fun ts => ∀ t ∈ ts, motive t)
    var (fun f ts ih => app f ts ih) (fun _ h => absurd h List.not_mem_nil)
    (fun t ts ht hts u hu => by
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ht
      · exact hts u hu) t

/-- A term respects the arity `ar` when its symbol takes `ar f` arguments, each of which
respects it. -/
theorem respectsArity_app_iff {ar : Symbol → ℕ} {f : Symbol} {ts : List (RankedTerm Symbol)} :
    RespectsArity ar (.app f ts) ↔ ts.length = ar f ∧ ∀ t ∈ ts, RespectsArity ar t := by
  simp only [RespectsArity, respectsArityList_iff]

/-- A variable respects every arity. -/
@[simp] theorem respectsArity_var {ar : Symbol → ℕ} (x : ℕ) :
    RespectsArity ar (.var x : RankedTerm Symbol) :=
  trivial

/-! ## Variables -/

mutual

/-- The variables of a term. -/
def vars : RankedTerm Symbol → Finset ℕ
  | .var x => {x}
  | .app _ ts => varsList ts

/-- The variables of the terms of a list. -/
def varsList : List (RankedTerm Symbol) → Finset ℕ
  | [] => ∅
  | t :: ts => vars t ∪ varsList ts

end

/-- The variables of a list are those of its terms. -/
theorem mem_varsList {x : ℕ} :
    ∀ ts : List (RankedTerm Symbol), x ∈ varsList ts ↔ ∃ t ∈ ts, x ∈ vars t
  | [] => by simp [varsList]
  | t :: ts => by simp [varsList, mem_varsList ts]

/-- A variable is its own only variable. -/
@[simp] theorem vars_var (x : ℕ) : vars (.var x : RankedTerm Symbol) = {x} := by
  simp [vars]

/-- The variables of an application are those of its arguments. -/
@[simp] theorem mem_vars_app {x : ℕ} {f : Symbol} {ts : List (RankedTerm Symbol)} :
    x ∈ vars (.app f ts) ↔ ∃ t ∈ ts, x ∈ vars t := by
  rw [vars, mem_varsList]

/-! ## Symbols -/

mutual

/-- The symbols that occur in a term. -/
def symbols : RankedTerm Symbol → Set Symbol
  | .var _ => ∅
  | .app f ts => insert f (symbolsList ts)

/-- The symbols that occur in the terms of a list. -/
def symbolsList : List (RankedTerm Symbol) → Set Symbol
  | [] => ∅
  | t :: ts => symbols t ∪ symbolsList ts

end

/-- The symbols of a list are those of its terms. -/
theorem mem_symbolsList {c : Symbol} :
    ∀ ts : List (RankedTerm Symbol), c ∈ symbolsList ts ↔ ∃ t ∈ ts, c ∈ symbols t
  | [] => by simp [symbolsList]
  | t :: ts => by simp [symbolsList, mem_symbolsList ts]

/-- No symbol occurs in a variable. -/
@[simp] theorem symbols_var (x : ℕ) : symbols (.var x : RankedTerm Symbol) = ∅ := by
  simp [symbols]

/-- The symbols of an application: its own and those of its arguments. -/
@[simp] theorem mem_symbols_app {c f : Symbol} {ts : List (RankedTerm Symbol)} :
    c ∈ symbols (.app f ts) ↔ c = f ∨ ∃ t ∈ ts, c ∈ symbols t := by
  rw [symbols, Set.mem_insert_iff, mem_symbolsList]

/-- Finitely many symbols occur in a term. -/
theorem finite_symbols (t : RankedTerm Symbol) : (symbols t).Finite := by
  induction t using induction with
  | var x => simp
  | app f ts ih =>
    rw [symbols]
    refine Set.Finite.insert f ?_
    clear f
    induction ts with
    | nil => simp [symbolsList]
    | cons t ts ihts =>
      rw [symbolsList]
      exact (ih t (by simp)).union (ihts fun u hu => ih u (by simp [hu]))

/-! ## Size -/

mutual

/-- The size of a term in function notation: the number of occurrences of symbols and variables in
it, an application `f(t_1, …, t_k)` counting its symbol once. Paper II prints an application with
`k ≥ 2` as a tuple closed by `nil`, which `tupleSize` counts as well. -/
def size : RankedTerm Symbol → ℕ
  | .var _ => 1
  | .app _ ts => sizeList ts + 1

/-- The sum of the sizes of the terms of a list. -/
def sizeList : List (RankedTerm Symbol) → ℕ
  | [] => 0
  | t :: ts => size t + sizeList ts

end

/-- The size of a list is the sum of the sizes of its terms. -/
theorem sizeList_eq_sum : ∀ ts : List (RankedTerm Symbol), sizeList ts = (ts.map size).sum
  | [] => rfl
  | t :: ts => by rw [sizeList, sizeList_eq_sum ts, List.map_cons, List.sum_cons]

/-- A variable has size `1`. -/
@[simp] theorem size_var (x : ℕ) : size (.var x : RankedTerm Symbol) = 1 := by
  simp [size]

/-- An application counts its symbol and the occurrences in its arguments. -/
theorem size_app (f : Symbol) (ts : List (RankedTerm Symbol)) :
    size (.app f ts) = (ts.map size).sum + 1 := by
  rw [size, sizeList_eq_sum]

mutual

/-- The size of a term as Paper II prints it (Section 3.6): the number of occurrences of symbols
and variables in it, where an application `f(t_1, …, t_k)` is the pair `(f, t_1)` when `k = 1`
and the tuple `(f, (t_1, (…, (t_k, nil))))` when `k ≥ 2`, with one occurrence of `nil`. -/
def tupleSize : RankedTerm Symbol → ℕ
  | .var _ => 1
  | .app _ ts => tupleSizeList ts + 1 + if 2 ≤ ts.length then 1 else 0

/-- The sum of the sizes of the terms of a list, as Paper II prints them. -/
def tupleSizeList : List (RankedTerm Symbol) → ℕ
  | [] => 0
  | t :: ts => tupleSize t + tupleSizeList ts

end

/-- The printed size of a list is the sum of the printed sizes of its terms. -/
theorem tupleSizeList_eq_sum :
    ∀ ts : List (RankedTerm Symbol), tupleSizeList ts = (ts.map tupleSize).sum
  | [] => rfl
  | t :: ts => by rw [tupleSizeList, tupleSizeList_eq_sum ts, List.map_cons, List.sum_cons]

/-- A variable has the printed size `1`. -/
@[simp] theorem tupleSize_var (x : ℕ) : tupleSize (.var x : RankedTerm Symbol) = 1 := by
  simp [tupleSize]

/-- A printed application counts its symbol, the occurrences in its arguments and, with two
arguments or more, the `nil` that closes its tuple. -/
theorem tupleSize_app (f : Symbol) (ts : List (RankedTerm Symbol)) :
    tupleSize (.app f ts) = (ts.map tupleSize).sum + 1 + if 2 ≤ ts.length then 1 else 0 := by
  rw [tupleSize, tupleSizeList_eq_sum]

/-! ## Substitution -/

/-- Substituting `τ` and then `σ` substitutes the values of `τ` under `σ`. -/
theorem subst_subst (σ τ : ℕ → RankedTerm Symbol) (t : RankedTerm Symbol) :
    subst σ (subst τ t) = subst (fun x => subst σ (τ x)) t := by
  induction t using induction with
  | var x => rfl
  | app f ts ih =>
    simp only [subst_app, List.map_map, RankedTerm.app.injEq, true_and]
    exact List.map_congr_left fun t ht => ih t ht

/-- A substitution acts on a term through the variables of the term only. -/
theorem subst_congr {σ τ : ℕ → RankedTerm Symbol} {t : RankedTerm Symbol}
    (h : ∀ x ∈ vars t, σ x = τ x) : subst σ t = subst τ t := by
  induction t using induction with
  | var x => exact h x (by simp)
  | app f ts ih =>
    simp only [subst_app, RankedTerm.app.injEq, true_and]
    exact List.map_congr_left fun t ht => ih t ht fun x hx => h x (mem_vars_app.2 ⟨t, ht, hx⟩)

/-- The identity substitution. -/
@[simp] theorem subst_var_self (t : RankedTerm Symbol) : subst RankedTerm.var t = t := by
  induction t using induction with
  | var x => rfl
  | app f ts ih =>
    simp only [subst_app, RankedTerm.app.injEq, true_and]
    have h : ts.map (subst RankedTerm.var) = ts.map id := List.map_congr_left ih
    rw [h, List.map_id]

/-- The variables of an instance: those of the values of the variables of the term. -/
theorem mem_vars_subst {σ : ℕ → RankedTerm Symbol} {x : ℕ} {t : RankedTerm Symbol} :
    x ∈ vars (subst σ t) ↔ ∃ y ∈ vars t, x ∈ vars (σ y) := by
  induction t using induction with
  | var y => simp
  | app f ts ih =>
    simp only [subst_app, mem_vars_app, List.mem_map]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩
      obtain ⟨y, hy, hxy⟩ := (ih t ht).1 hx
      exact ⟨y, ⟨t, ht, hy⟩, hxy⟩
    · rintro ⟨y, ⟨t, ht, hy⟩, hxy⟩
      exact ⟨_, ⟨t, ht, rfl⟩, (ih t ht).2 ⟨y, hy, hxy⟩⟩

/-- The variables of an instance, as a union over the variables of the term. -/
theorem vars_subst (σ : ℕ → RankedTerm Symbol) (t : RankedTerm Symbol) :
    vars (subst σ t) = (vars t).biUnion fun y => vars (σ y) := by
  ext x
  rw [mem_vars_subst, Finset.mem_biUnion]

/-! ## Replacing symbols by variables -/

mutual

/-- Replace each application of a symbol `c` with `k c = some z` by the variable `z`. -/
def replace (k : Symbol → Option ℕ) : RankedTerm Symbol → RankedTerm Symbol
  | .var x => .var x
  | .app f ts =>
    match k f with
    | some z => .var z
    | none => .app f (replaceList k ts)

/-- Replace symbols by variables in each term of a list. -/
def replaceList (k : Symbol → Option ℕ) : List (RankedTerm Symbol) → List (RankedTerm Symbol)
  | [] => []
  | t :: ts => replace k t :: replaceList k ts

end

/-- `replaceList` replaces symbols in each term of the list. -/
theorem replaceList_eq_map (k : Symbol → Option ℕ) :
    ∀ ts : List (RankedTerm Symbol), replaceList k ts = ts.map (replace k)
  | [] => rfl
  | t :: ts => by rw [replaceList, replaceList_eq_map k ts, List.map_cons]

/-- Replacing symbols keeps a variable. -/
@[simp] theorem replace_var (k : Symbol → Option ℕ) (x : ℕ) :
    replace k (.var x : RankedTerm Symbol) = .var x := by
  simp [replace]

/-- An application of a symbol that is not replaced keeps its symbol. -/
theorem replace_app_of_eq_none {k : Symbol → Option ℕ} {f : Symbol} (h : k f = none)
    (ts : List (RankedTerm Symbol)) : replace k (.app f ts) = .app f (ts.map (replace k)) := by
  simp only [replace, h, replaceList_eq_map]

/-- An application of a replaced symbol becomes its variable. -/
theorem replace_app_of_eq_some {k : Symbol → Option ℕ} {f : Symbol} {z : ℕ} (h : k f = some z)
    (ts : List (RankedTerm Symbol)) : replace k (.app f ts) = .var z := by
  simp only [replace, h]

/-- Replacing symbols by variables keeps arities. -/
theorem respectsArity_replace {ar : Symbol → ℕ} (k : Symbol → Option ℕ) {t : RankedTerm Symbol}
    (ht : RespectsArity ar t) : RespectsArity ar (replace k t) := by
  induction t using induction with
  | var x => trivial
  | app f ts ih =>
    rcases hk : k f with _ | z
    · rw [replace_app_of_eq_none hk, respectsArity_app_iff, List.length_map]
      obtain ⟨hlen, hts⟩ := respectsArity_app_iff.1 ht
      refine ⟨hlen, fun u hu => ?_⟩
      obtain ⟨t, htm, rfl⟩ := List.mem_map.1 hu
      exact ih t htm (hts t htm)
    · rw [replace_app_of_eq_some hk]
      trivial

/-- Replacing symbols commutes with substitution into a term in which no replaced symbol
occurs. -/
theorem replace_subst {k : Symbol → Option ℕ} {σ : ℕ → RankedTerm Symbol} {t : RankedTerm Symbol}
    (h : ∀ c ∈ symbols t, k c = none) :
    replace k (subst σ t) = subst (fun x => replace k (σ x)) t := by
  induction t using induction with
  | var x => rfl
  | app f ts ih =>
    have hf : k f = none := h f (mem_symbols_app.2 (Or.inl rfl))
    rw [subst_app, replace_app_of_eq_none hf, subst_app, List.map_map]
    simp only [RankedTerm.app.injEq, true_and]
    exact List.map_congr_left fun t ht =>
      ih t ht fun c hc => h c (mem_symbols_app.2 (Or.inr ⟨t, ht, hc⟩))

/-- Two substitutions that give a term the same instance agree at the variables of the term. -/
theorem eq_on_vars_of_subst_eq {σ τ : ℕ → RankedTerm Symbol} {t : RankedTerm Symbol}
    (h : subst σ t = subst τ t) {x : ℕ} (hx : x ∈ vars t) : σ x = τ x := by
  induction t using induction with
  | var y =>
    rw [vars_var, Finset.mem_singleton] at hx
    subst hx
    simpa using h
  | app f ts ih =>
    obtain ⟨u, hu, hxu⟩ := mem_vars_app.1 hx
    simp only [subst_app, RankedTerm.app.injEq, true_and, List.map_inj_left] at h
    exact ih u hu (h u hu) hxu

/-- A substitution that gives a term an instance that respects arities gives every variable of
the term a value that respects arities. -/
theorem respectsArity_of_respectsArity_subst {ar : Symbol → ℕ} {σ : ℕ → RankedTerm Symbol}
    {t : RankedTerm Symbol} (h : RespectsArity ar (subst σ t)) {x : ℕ} (hx : x ∈ vars t) :
    RespectsArity ar (σ x) := by
  induction t using induction with
  | var y =>
    rw [vars_var, Finset.mem_singleton] at hx
    subst hx
    simpa using h
  | app f ts ih =>
    obtain ⟨u, hu, hxu⟩ := mem_vars_app.1 hx
    rw [subst_app, respectsArity_app_iff] at h
    exact ih u hu (h.2 _ (List.mem_map.2 ⟨u, hu, rfl⟩)) hxu

end RankedTerm
end TranscendentalSyntax
