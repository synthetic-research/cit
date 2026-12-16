import TranscendentalSyntax.Terms.Term
import TranscendentalSyntax.Terms.Lists
import TranscendentalSyntax.Terms.Unification.PrincipalUnifier
import TranscendentalSyntax.Terms.Unification.FiniteUnification
import TranscendentalSyntax.Terms.Unification.TotalUnification
import TranscendentalSyntax.Terms.Unification.TotalExecutableUnifier

/-!
# ES2022's terms and their encoding as binary terms

Eng and Seiller's terms (ES2022, Appendix A) are first-order terms: a variable, or a
function symbol applied to a list of arguments. This module defines them, their
substitution and the solutions of their systems of equations, and encodes them as the
binary terms of `Terms/`. With a designated symbol `nil`,

  `x ↦ x` and `f(t₁, …, tₙ) ↦ pair (symbol f) [t₁, …, tₙ]`,

where the list `[t₁, …, tₙ]` is `pair t₁ (… (pair tₙ (symbol nil)))`, written
`Term.list nil [t₁, …, tₙ]` (`Terms/Lists`; docs/reconstruction.md §2.1; `encode_app`).

Proved here, for any symbol `nil`:

* the encoding is injective (`encode_injective`) and commutes with substitution
  (`encode_subst`); `decode` is a left inverse of it (`decode_encode`);
* it preserves and reflects solutions: `θ` solves a system exactly when its encoding
  solves the encoded system (`solves_encodeSubst_iff`), every solution of the encoded
  system decodes to a solution (`solves_decodeSubst`), and the two systems are solvable
  together (`solvable_iff`);
* it preserves and reflects principal solutions: `θ` is principal exactly when its
  encoding is (`principal_encodeSubst_iff`), and every principal solution of the encoded
  system takes encoded values everywhere and decodes to a principal solution
  (`principal_decodeSubst`);
* every solvable system has a principal solution (`exists_principal`), with values that
  respect an arity whenever the system's terms do (`exists_principal_respectsArity`). This
  is the existence of ES2022's `solution(P)` (Appendix A, Theorem A.6).

Reflection rests on one property of the certified unifier: started on an encoded system,
it eliminates a variable only against an encoded term, so its principal solution takes
encoded values (`term_values_of_derivation`, after the bridge of the archived library,
`BinaryUnifierGrammar`). Any other principal solution of the same system is an instance
of it by a substitution that maps the variables of its values to variables
(`subst_eq_of_subst_subst_eq`), so it takes encoded values too.

The terms here carry their lists of arguments without an arity, since unification never
consults arities. ES2022's terms are the terms that respect an arity `ar`
(`RespectsArity`).
-/

namespace TranscendentalSyntax

universe u

/-- ES2022's terms (Appendix A): a variable, or a function symbol applied to a list of
arguments. Arities are not imposed; `RankedTerm.RespectsArity` states them. -/
inductive RankedTerm (Symbol : Type u) where
  | var : Nat → RankedTerm Symbol
  | app : Symbol → List (RankedTerm Symbol) → RankedTerm Symbol

namespace RankedTerm

variable {Symbol : Type u}

/-! ## Substitution and arities -/

mutual

/-- Apply a substitution, a map from variables to terms (ES2022, Appendix A):
`θ(f(u₁, …, uₖ)) = f(θ(u₁), …, θ(uₖ))`. -/
def subst (θ : Nat → RankedTerm Symbol) : RankedTerm Symbol → RankedTerm Symbol
  | .var x => θ x
  | .app f ts => .app f (substList θ ts)

/-- Apply a substitution to each term of a list. -/
def substList (θ : Nat → RankedTerm Symbol) :
    List (RankedTerm Symbol) → List (RankedTerm Symbol)
  | [] => []
  | t :: ts => subst θ t :: substList θ ts

end

theorem substList_eq_map (θ : Nat → RankedTerm Symbol) :
    ∀ ts : List (RankedTerm Symbol), substList θ ts = ts.map (subst θ)
  | [] => rfl
  | t :: ts => by simp only [substList, List.map_cons, substList_eq_map θ ts]

@[simp] theorem subst_var (θ : Nat → RankedTerm Symbol) (x : Nat) :
    subst θ (.var x) = θ x := rfl

@[simp] theorem subst_app (θ : Nat → RankedTerm Symbol) (f : Symbol)
    (ts : List (RankedTerm Symbol)) :
    subst θ (.app f ts) = .app f (ts.map (subst θ)) := by
  simp only [subst, substList_eq_map]

mutual

/-- A term respects the arity `ar` when each symbol `f` in it is applied to `ar f`
arguments: ES2022's terms over a signature with arities (Appendix A). -/
def RespectsArity (ar : Symbol → Nat) : RankedTerm Symbol → Prop
  | .var _ => True
  | .app f ts => ts.length = ar f ∧ RespectsArityList ar ts

/-- Every term of a list respects the arity `ar`. -/
def RespectsArityList (ar : Symbol → Nat) : List (RankedTerm Symbol) → Prop
  | [] => True
  | t :: ts => RespectsArity ar t ∧ RespectsArityList ar ts

end

theorem respectsArityList_iff (ar : Symbol → Nat) :
    ∀ ts : List (RankedTerm Symbol), RespectsArityList ar ts ↔ ∀ t ∈ ts, RespectsArity ar t
  | [] => by simp [RespectsArityList]
  | t :: ts => by simp [RespectsArityList, respectsArityList_iff ar ts]

mutual

/-- Substituting terms that respect an arity keeps it. -/
theorem respectsArity_subst (ar : Symbol → Nat) {θ : Nat → RankedTerm Symbol}
    (hθ : ∀ x, RespectsArity ar (θ x)) :
    ∀ t : RankedTerm Symbol, RespectsArity ar t → RespectsArity ar (subst θ t)
  | .var x, _ => hθ x
  | .app f ts, h => by
      simp only [RespectsArity] at h
      simp only [subst, RespectsArity]
      refine ⟨?_, respectsArityList_subst ar hθ ts h.2⟩
      rw [substList_eq_map, List.length_map]
      exact h.1

/-- Substituting terms that respect an arity keeps it, in a list. -/
theorem respectsArityList_subst (ar : Symbol → Nat) {θ : Nat → RankedTerm Symbol}
    (hθ : ∀ x, RespectsArity ar (θ x)) :
    ∀ ts : List (RankedTerm Symbol), RespectsArityList ar ts →
      RespectsArityList ar (substList θ ts)
  | [], _ => trivial
  | t :: ts, h => by
      simp only [RespectsArityList] at h
      simp only [substList, RespectsArityList]
      exact ⟨respectsArity_subst ar hθ t h.1, respectsArityList_subst ar hθ ts h.2⟩

end

/-! ## The encoding -/

mutual

/-- The encoding of ES2022's terms as binary terms: `x ↦ x` and
`f(t₁, …, tₙ) ↦ pair (symbol f) [t₁, …, tₙ]` (`encode_app`). -/
def encode (nil : Symbol) : RankedTerm Symbol → Term Symbol
  | .var x => .var x
  | .app f ts => .pair (.symbol f) (encodeList nil ts)

/-- The encoding of a list of arguments: the list of their encodings (`encodeList_eq`). -/
def encodeList (nil : Symbol) : List (RankedTerm Symbol) → Term Symbol
  | [] => .symbol nil
  | t :: ts => .pair (encode nil t) (encodeList nil ts)

end

theorem encodeList_eq (nil : Symbol) :
    ∀ ts : List (RankedTerm Symbol), encodeList nil ts = Term.list nil (ts.map (encode nil))
  | [] => rfl
  | t :: ts => by simp only [encodeList, List.map_cons, Term.list_cons, encodeList_eq nil ts]

@[simp] theorem encode_var (nil : Symbol) (x : Nat) :
    encode nil (.var x : RankedTerm Symbol) = .var x := rfl

/-- `f(t₁, …, tₙ)` is encoded as `pair (symbol f) [t₁, …, tₙ]`. -/
theorem encode_app (nil : Symbol) (f : Symbol) (ts : List (RankedTerm Symbol)) :
    encode nil (.app f ts) = .pair (.symbol f) (Term.list nil (ts.map (encode nil))) := by
  simp only [encode, encodeList_eq]

/-- The encoding of a substitution: its values encoded. -/
def encodeSubst (nil : Symbol) (θ : Nat → RankedTerm Symbol) : Nat → Term Symbol :=
  fun x => encode nil (θ x)

mutual

/-- The encoding commutes with substitution. -/
theorem encode_subst (nil : Symbol) (θ : Nat → RankedTerm Symbol) :
    ∀ t : RankedTerm Symbol, encode nil (subst θ t) = (encode nil t).subst (encodeSubst nil θ)
  | .var _ => rfl
  | .app f ts => by
      simp only [subst, encode, Term.subst_pair, Term.subst_symbol,
        encodeList_subst nil θ ts]

/-- The encoding commutes with substitution, on lists of arguments. -/
theorem encodeList_subst (nil : Symbol) (θ : Nat → RankedTerm Symbol) :
    ∀ ts : List (RankedTerm Symbol),
      encodeList nil (substList θ ts) = (encodeList nil ts).subst (encodeSubst nil θ)
  | [] => rfl
  | t :: ts => by
      simp only [substList, encodeList, Term.subst_pair, encode_subst nil θ t,
        encodeList_subst nil θ ts]

end

/-! ## Decoding -/

mutual

/-- Decoding, a left inverse of every encoding (`decode_encode`). A binary term that
encodes no term goes to the variable `0`. -/
def decode : Term Symbol → RankedTerm Symbol
  | .var x => .var x
  | .pair (.symbol f) args => .app f (decodeList args)
  | _ => .var 0

/-- Decoding of a list of arguments. -/
def decodeList : Term Symbol → List (RankedTerm Symbol)
  | .pair a b => decode a :: decodeList b
  | _ => []

end

/-- The decoding of a substitution: its values decoded. -/
def decodeSubst (μ : Nat → Term Symbol) : Nat → RankedTerm Symbol :=
  fun x => decode (μ x)

mutual

theorem decode_encode (nil : Symbol) : ∀ t : RankedTerm Symbol, decode (encode nil t) = t
  | .var _ => rfl
  | .app f ts => by simp only [encode, decode, decodeList_encodeList nil ts]

theorem decodeList_encodeList (nil : Symbol) :
    ∀ ts : List (RankedTerm Symbol), decodeList (encodeList nil ts) = ts
  | [] => by simp [encodeList, decodeList]
  | t :: ts => by
      simp only [encodeList, decodeList, decode_encode nil t, decodeList_encodeList nil ts]

end

theorem decodeSubst_encodeSubst (nil : Symbol) (θ : Nat → RankedTerm Symbol) :
    decodeSubst (encodeSubst nil θ) = θ :=
  funext fun x => decode_encode nil (θ x)

/-- The encoding is injective. -/
theorem encode_injective (nil : Symbol) {t u : RankedTerm Symbol}
    (h : encode nil t = encode nil u) : t = u := by
  rw [← decode_encode nil t, h, decode_encode]

mutual

/-- Decoding an instance of an encoded term: whatever the substitution's values, decoding
commutes with it. -/
theorem decode_subst_encode (nil : Symbol) (τ : Nat → Term Symbol) :
    ∀ t : RankedTerm Symbol, decode ((encode nil t).subst τ) = subst (decodeSubst τ) t
  | .var _ => rfl
  | .app f ts => by
      simp only [encode, Term.subst_pair, Term.subst_symbol, decode, subst,
        decodeList_subst_encodeList nil τ ts]

theorem decodeList_subst_encodeList (nil : Symbol) (τ : Nat → Term Symbol) :
    ∀ ts : List (RankedTerm Symbol),
      decodeList ((encodeList nil ts).subst τ) = substList (decodeSubst τ) ts
  | [] => by simp [encodeList, decodeList, substList]
  | t :: ts => by
      simp only [encodeList, Term.subst_pair, decodeList, substList,
        decode_subst_encode nil τ t, decodeList_subst_encodeList nil τ ts]

end

/-! ## Systems of equations -/

/-- An equation between two terms. -/
abbrev Equation (Symbol : Type u) := RankedTerm Symbol × RankedTerm Symbol

/-- A solution of a system of equations (ES2022, Appendix A): a substitution that makes the
two sides of each equation equal. -/
def Solves (eqs : List (Equation Symbol)) (θ : Nat → RankedTerm Symbol) : Prop :=
  ∀ e ∈ eqs, subst θ e.1 = subst θ e.2

/-- A principal solution: a solution of which every solution is an instance, by one
substitution applied to its values. ES2022's `solution(P)` is the most general solution,
unique up to renaming (Appendix A, Theorem A.6). -/
def Principal (eqs : List (Equation Symbol)) (θ : Nat → RankedTerm Symbol) : Prop :=
  Solves eqs θ ∧ ∀ ρ, Solves eqs ρ → ∃ τ : Nat → RankedTerm Symbol, ∀ x, ρ x = subst τ (θ x)

/-- The encoded system: each equation with both sides encoded. -/
def encodeSystem (nil : Symbol) (eqs : List (Equation Symbol)) :
    List (FiniteUnification.Equation Symbol) :=
  eqs.map fun e => (encode nil e.1, encode nil e.2)

/-- **The encoding preserves and reflects solutions**, for solutions of the form
`encodeSubst nil θ`. -/
theorem solves_encodeSubst_iff (nil : Symbol) (eqs : List (Equation Symbol))
    (θ : Nat → RankedTerm Symbol) :
    FiniteUnification.Solves (encodeSystem nil eqs) (encodeSubst nil θ) ↔ Solves eqs θ := by
  constructor
  · intro h e he
    apply encode_injective nil
    rw [encode_subst, encode_subst]
    exact h _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  · intro h e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    change (encode nil e'.1).subst (encodeSubst nil θ) =
      (encode nil e'.2).subst (encodeSubst nil θ)
    rw [← encode_subst, ← encode_subst, h e' he']

/-- **Every solution of an encoded system decodes to a solution**, whatever its values. -/
theorem solves_decodeSubst {nil : Symbol} {eqs : List (Equation Symbol)}
    {μ : Nat → Term Symbol} (h : FiniteUnification.Solves (encodeSystem nil eqs) μ) :
    Solves eqs (decodeSubst μ) := by
  intro e he
  rw [← decode_subst_encode nil, ← decode_subst_encode nil]
  exact congrArg decode (h _ (List.mem_map.mpr ⟨e, he, rfl⟩))

/-- A system and its encoding are solvable together. -/
theorem solvable_iff (nil : Symbol) (eqs : List (Equation Symbol)) :
    (∃ μ, FiniteUnification.Solves (encodeSystem nil eqs) μ) ↔ ∃ θ, Solves eqs θ :=
  ⟨fun ⟨_, h⟩ => ⟨_, solves_decodeSubst h⟩,
    fun ⟨θ, h⟩ => ⟨_, (solves_encodeSubst_iff nil eqs θ).mpr h⟩⟩

/-! ## The certified unifier keeps to encodings

Ported from the archived library's `BinaryUnifierGrammar`, with variables encoded as
themselves. -/

/-- A set of terms closed as a term grammar is: it contains the variables, the arguments
of its applications, and the instances of its terms by substitutions with values in it.
All terms form one (`closed_true`), and so do the terms that respect an arity
(`closed_respectsArity`). -/
structure Closed (good : RankedTerm Symbol → Prop) : Prop where
  var_mem : ∀ x, good (.var x)
  arg_mem : ∀ f ts, good (.app f ts) → ∀ t ∈ ts, good t
  subst_mem : ∀ θ t, (∀ x, good (θ x)) → good t → good (subst θ t)

theorem closed_true : Closed (fun _ : RankedTerm Symbol => True) :=
  ⟨fun _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩

theorem closed_respectsArity (ar : Symbol → Nat) : Closed (RespectsArity ar) where
  var_mem _ := trivial
  arg_mem f ts h := by
    simp only [RespectsArity] at h
    exact (respectsArityList_iff ar ts).mp h.2
  subst_mem _ t hθ ht := respectsArity_subst ar hθ t ht

/-- The parts of an encoded term: an encoded term, an encoded list of arguments, or a head
symbol. -/
inductive Part where
  | term
  | arguments
  | head

/-- `b` is a part of the given kind of an encoding of terms in `good`. -/
def Part.Holds (good : RankedTerm Symbol → Prop) (nil : Symbol) :
    Part → Term Symbol → Prop
  | .term, b => ∃ t, good t ∧ encode nil t = b
  | .arguments, b => ∃ ts, (∀ t ∈ ts, good t) ∧ encodeList nil ts = b
  | .head, b => ∃ f, Term.symbol f = b

/-- An equation whose two sides are parts of the same kind. -/
def Aligned (good : RankedTerm Symbol → Prop) (nil : Symbol)
    (e : FiniteUnification.Equation Symbol) : Prop :=
  ∃ k : Part, k.Holds good nil e.1 ∧ k.Holds good nil e.2

variable {good : RankedTerm Symbol → Prop} {nil : Symbol}

/-- An encoded term is the encoding of its decoding. -/
theorem term_holds_iff {b : Term Symbol} :
    Part.term.Holds good nil b ↔ good (decode b) ∧ encode nil (decode b) = b := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [decode_encode]
    exact ⟨ht, rfl⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, h₁, h₂⟩

/-- A substitution whose values encode terms in `good` keeps each kind of part. -/
theorem Part.holds_subst (hc : Closed good) {ν : Nat → Term Symbol}
    (hν : ∀ x, Part.term.Holds good nil (ν x)) :
    ∀ (k : Part) (b : Term Symbol), k.Holds good nil b → k.Holds good nil (b.subst ν) := by
  have hfun : encodeSubst nil (decodeSubst ν) = ν :=
    funext fun x => (term_holds_iff.mp (hν x)).2
  have hgood : ∀ x, good (decodeSubst ν x) := fun x => (term_holds_iff.mp (hν x)).1
  intro k b hb
  cases k with
  | term =>
      obtain ⟨t, ht, rfl⟩ := hb
      refine ⟨subst (decodeSubst ν) t, hc.subst_mem _ t hgood ht, ?_⟩
      rw [encode_subst, hfun]
  | arguments =>
      obtain ⟨ts, hts, rfl⟩ := hb
      refine ⟨substList (decodeSubst ν) ts, ?_, ?_⟩
      · intro t ht
        rw [substList_eq_map] at ht
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        exact hc.subst_mem _ t' hgood (hts t' ht')
      · rw [encodeList_subst, hfun]
  | head =>
      obtain ⟨f, rfl⟩ := hb
      exact ⟨f, rfl⟩

/-- In an aligned equation with a variable on the left, the right side is an encoded term:
an argument list or a head symbol is never a variable. -/
theorem aligned_var {z : Nat} {b : Term Symbol} (h : Aligned good nil (.var z, b)) :
    Part.term.Holds good nil b := by
  obtain ⟨k, h₁, h₂⟩ := h
  cases k with
  | term => exact h₂
  | arguments =>
      obtain ⟨ts, _, hts⟩ := h₁
      cases ts <;> simp [encodeList] at hts
  | head =>
      obtain ⟨f, hf⟩ := h₁
      cases hf

/-- Decomposing an aligned equation between pairs gives two aligned equations: head symbols
and argument lists from encoded terms, encoded terms and argument lists from argument
lists. -/
theorem aligned_pair (hc : Closed good) {a b c d : Term Symbol}
    (h : Aligned good nil (.pair a b, .pair c d)) :
    Aligned good nil (a, c) ∧ Aligned good nil (b, d) := by
  obtain ⟨k, h₁, h₂⟩ := h
  cases k with
  | term =>
      obtain ⟨t, ht, h₁⟩ := h₁
      obtain ⟨t', ht', h₂⟩ := h₂
      cases t with
      | var _ => simp [encode] at h₁
      | app f ts =>
          cases t' with
          | var _ => simp [encode] at h₂
          | app f' ts' =>
              simp only [encode, Term.pair.injEq] at h₁ h₂
              obtain ⟨rfl, rfl⟩ := h₁
              obtain ⟨rfl, rfl⟩ := h₂
              exact ⟨⟨.head, ⟨f, rfl⟩, ⟨f', rfl⟩⟩,
                ⟨.arguments, ⟨ts, hc.arg_mem f ts ht, rfl⟩,
                  ⟨ts', hc.arg_mem f' ts' ht', rfl⟩⟩⟩
  | arguments =>
      obtain ⟨ts, hts, h₁⟩ := h₁
      obtain ⟨ts', hts', h₂⟩ := h₂
      cases ts with
      | nil => simp [encodeList] at h₁
      | cons t ts =>
          cases ts' with
          | nil => simp [encodeList] at h₂
          | cons t' ts' =>
              simp only [encodeList, Term.pair.injEq] at h₁ h₂
              obtain ⟨rfl, rfl⟩ := h₁
              obtain ⟨rfl, rfl⟩ := h₂
              exact ⟨⟨.term, ⟨t, hts t (by simp), rfl⟩, ⟨t', hts' t' (by simp), rfl⟩⟩,
                ⟨.arguments, ⟨ts, fun x hx => hts x (by simp [hx]), rfl⟩,
                  ⟨ts', fun x hx => hts' x (by simp [hx]), rfl⟩⟩⟩
  | head =>
      obtain ⟨f, hf⟩ := h₁
      cases hf

/-- **A unification derivation started on aligned equations eliminates variables only
against encoded terms**, so its result takes encoded values: each value encodes a term in
`good`. Ported from `ScopedTerm.alignedDerivation_preserves_source` (archived library,
`BinaryUnifierGrammar`). -/
theorem term_values_of_derivation (hc : Closed good)
    {eqs : List (FiniteUnification.Equation Symbol)} {μ : Nat → Term Symbol}
    (h : FiniteUnification.Derivation eqs μ) :
    (∀ e ∈ eqs, Aligned good nil e) → ∀ x, Part.term.Holds good nil (μ x) := by
  induction h with
  | empty =>
      intro _ x
      exact ⟨.var x, hc.var_mem x, rfl⟩
  | @reflexive t eqs μ rest ih =>
      intro hal
      exact ih fun e he => hal e (List.mem_cons_of_mem _ he)
  | @orient t z eqs μ rest ih =>
      intro hal
      apply ih
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · obtain ⟨k, h₁, h₂⟩ := hal (t, .var z) List.mem_cons_self
        exact ⟨k, h₂, h₁⟩
      · exact hal e (List.mem_cons_of_mem _ he)
  | @pair a b c d eqs μ rest ih =>
      intro hal
      obtain ⟨hac, hbd⟩ := aligned_pair hc (hal _ List.mem_cons_self)
      apply ih
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hac
      rcases List.mem_cons.mp he with rfl | he
      · exact hbd
      · exact hal e (List.mem_cons_of_mem _ he)
  | @eliminate z rhs eqs ν habsent rest ih =>
      intro hal
      have hrhs : Part.term.Holds good nil rhs := aligned_var (hal _ List.mem_cons_self)
      have hpivot : ∀ x, Part.term.Holds good nil (Term.single z rhs x) := by
        intro x
        by_cases hx : x = z
        · subst hx
          rw [Term.single_self]
          exact hrhs
        · rw [Term.single_other z x rhs hx]
          exact ⟨.var x, hc.var_mem x, rfl⟩
      have hν := ih fun e he => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        obtain ⟨k, h₁, h₂⟩ := hal e' (List.mem_cons_of_mem _ he')
        exact ⟨k, Part.holds_subst hc hpivot k _ h₁, Part.holds_subst hc hpivot k _ h₂⟩
      intro x
      exact Part.holds_subst hc hν .term _ (hpivot x)

/-- **The certified unifier's solution of an encoded system is an encoding.** A solvable
system of terms in `good` has a solution `θ` with values in `good` whose encoding is a
principal solution of the encoded system. -/
theorem exists_encoded_principal (hc : Closed good) (nil : Symbol)
    {eqs : List (Equation Symbol)} (hgood : ∀ e ∈ eqs, good e.1 ∧ good e.2)
    (h : ∃ θ, Solves eqs θ) :
    ∃ θ, FiniteUnification.Principal (encodeSystem nil eqs) (encodeSubst nil θ) ∧
      ∀ x, good (θ x) := by
  classical
  obtain ⟨θ, hθ⟩ := h
  have hal : ∀ e ∈ encodeSystem nil eqs, Aligned good nil e := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact ⟨.term, ⟨e'.1, (hgood e' he').1, rfl⟩, ⟨e'.2, (hgood e' he').2, rfl⟩⟩
  cases TotalExecutableUnifier.solve (encodeSystem nil eqs) with
  | solved μ cert =>
      have hμ := term_values_of_derivation hc cert hal
      have hfun : encodeSubst nil (decodeSubst μ) = μ :=
        funext fun x => (term_holds_iff.mp (hμ x)).2
      refine ⟨decodeSubst μ, ?_, fun x => (term_holds_iff.mp (hμ x)).1⟩
      rw [hfun]
      exact cert.principal
  | impossible ref =>
      exact absurd ((solves_encodeSubst_iff nil eqs θ).mpr hθ) (ref _)

/-! ## Principal solutions -/

/-- If a second substitution undoes the first on `s`, the first maps the variables of `s`
to variables: on `s` it agrees with the encoding of its decoding. -/
theorem subst_eq_of_subst_subst_eq (nil : Symbol) :
    ∀ (s : Term Symbol) {τ τ' : Nat → Term Symbol}, (s.subst τ).subst τ' = s →
      s.subst τ = s.subst (encodeSubst nil (decodeSubst τ))
  | .var z, τ, τ', h => by
      change (τ z).subst τ' = .var z at h
      change τ z = encode nil (decode (τ z))
      cases hz : τ z with
      | var _ => rfl
      | symbol _ =>
          rw [hz] at h
          cases h
      | pair _ _ =>
          rw [hz] at h
          cases h
  | .symbol _, _, _, _ => rfl
  | .pair a b, τ, τ', h => by
      simp only [Term.subst_pair, Term.pair.injEq] at h ⊢
      exact ⟨subst_eq_of_subst_subst_eq nil a h.1, subst_eq_of_subst_subst_eq nil b h.2⟩

/-- **Reflection of principal solutions.** A principal solution of an encoded system takes
encoded values everywhere, and decodes to a principal solution of the system. -/
theorem principal_decodeSubst (nil : Symbol) {eqs : List (Equation Symbol)}
    {μ : Nat → Term Symbol} (h : FiniteUnification.Principal (encodeSystem nil eqs) μ) :
    encodeSubst nil (decodeSubst μ) = μ ∧ Principal eqs (decodeSubst μ) := by
  obtain ⟨θ₀, h₀, -⟩ := exists_encoded_principal closed_true nil
    (fun _ _ => ⟨trivial, trivial⟩) ⟨_, solves_decodeSubst h.1⟩
  obtain ⟨τ, hτ⟩ := h₀.2 μ h.1
  obtain ⟨τ', hτ'⟩ := h.2 _ h₀.1
  have henc : encodeSubst nil (decodeSubst μ) = μ := by
    funext x
    have hfix : ((encodeSubst nil θ₀ x).subst τ).subst τ' = encodeSubst nil θ₀ x := by
      rw [← hτ x, ← hτ' x]
    have hx : μ x = encode nil (subst (decodeSubst τ) (θ₀ x)) := by
      rw [hτ x, subst_eq_of_subst_subst_eq nil _ hfix, encode_subst]
      rfl
    change encode nil (decode (μ x)) = μ x
    rw [hx, decode_encode]
  refine ⟨henc, solves_decodeSubst h.1, fun ρ hρ => ?_⟩
  obtain ⟨σ, hσ⟩ := h.2 _ ((solves_encodeSubst_iff nil eqs ρ).mpr hρ)
  refine ⟨decodeSubst σ, fun x => ?_⟩
  have hx := congrArg decode (hσ x)
  rw [← congrFun henc x] at hx
  change decode (encode nil (ρ x)) =
    decode ((encode nil (decodeSubst μ x)).subst σ) at hx
  rw [decode_encode, decode_subst_encode] at hx
  exact hx

/-- **Preservation of principal solutions.** The encoding of a principal solution is a
principal solution of the encoded system. -/
theorem principal_encodeSubst (nil : Symbol) {eqs : List (Equation Symbol)}
    {θ : Nat → RankedTerm Symbol} (h : Principal eqs θ) :
    FiniteUnification.Principal (encodeSystem nil eqs) (encodeSubst nil θ) := by
  obtain ⟨θ₀, h₀, -⟩ := exists_encoded_principal closed_true nil
    (fun _ _ => ⟨trivial, trivial⟩) ⟨θ, h.1⟩
  refine ⟨(solves_encodeSubst_iff nil eqs θ).mpr h.1, fun ν hν => ?_⟩
  obtain ⟨τ, hτ⟩ := h₀.2 ν hν
  obtain ⟨κ, hκ⟩ := h.2 θ₀ ((solves_encodeSubst_iff nil eqs θ₀).mp h₀.1)
  refine ⟨fun y => (encode nil (κ y)).subst τ, fun x => ?_⟩
  rw [hτ x]
  change (encode nil (θ₀ x)).subst τ = _
  rw [hκ x, encode_subst, Term.subst_comp]
  rfl

/-- **The encoding preserves and reflects principal solutions.** -/
theorem principal_encodeSubst_iff (nil : Symbol) (eqs : List (Equation Symbol))
    (θ : Nat → RankedTerm Symbol) :
    FiniteUnification.Principal (encodeSystem nil eqs) (encodeSubst nil θ) ↔
      Principal eqs θ := by
  refine ⟨fun h => ?_, principal_encodeSubst nil⟩
  have := (principal_decodeSubst nil h).2
  rwa [decodeSubst_encodeSubst] at this

/-- **Every solvable system has a principal solution**, ES2022's `solution(P)` (Appendix A,
Theorem A.6), obtained through the encoding. -/
theorem exists_principal [Nonempty Symbol] {eqs : List (Equation Symbol)}
    (h : ∃ θ, Solves eqs θ) : ∃ θ, Principal eqs θ := by
  obtain ⟨nil⟩ := ‹Nonempty Symbol›
  obtain ⟨θ, hθ, -⟩ := exists_encoded_principal closed_true nil
    (fun _ _ => ⟨trivial, trivial⟩) h
  exact ⟨θ, (principal_encodeSubst_iff nil eqs θ).mp hθ⟩

/-- A solvable system whose terms respect an arity has a principal solution whose values
respect it: the principal solution stays among ES2022's terms. -/
theorem exists_principal_respectsArity [Nonempty Symbol] (ar : Symbol → Nat)
    {eqs : List (Equation Symbol)}
    (har : ∀ e ∈ eqs, RespectsArity ar e.1 ∧ RespectsArity ar e.2)
    (h : ∃ θ, Solves eqs θ) : ∃ θ, Principal eqs θ ∧ ∀ x, RespectsArity ar (θ x) := by
  obtain ⟨nil⟩ := ‹Nonempty Symbol›
  obtain ⟨θ, hθ, hgood⟩ := exists_encoded_principal (closed_respectsArity ar) nil har h
  exact ⟨θ, (principal_encodeSubst_iff nil eqs θ).mp hθ, hgood⟩

end RankedTerm

end TranscendentalSyntax
