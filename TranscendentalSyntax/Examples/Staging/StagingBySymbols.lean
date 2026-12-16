import TranscendentalSyntax.Staging.StagingBySymbols
import TranscendentalSyntax.Execution.Maximality
import TranscendentalSyntax.Examples.Tools.Shapes

/-!
# Staging by symbols: lost eligibility by instantiation

The paper's witness of instantiation for staging by symbols. The programme is

  `Φ = [+a(X), +b(X)] + [−b(0)] + [−a(Y), +c(Y)] + [−c(1)]`,

where `0` and `1` are constants. Staging by symbols executes the whole programme on the symbols
`{b, c}` first, and then the resolvents of the classes of that stage on all symbols; the direct
execution runs `Φ` on all symbols at once. The staged programme `T` is indexed by the classes of
the first stage, each with the resolvent of its representative. It is `Execution.resolvent Φ bc c`,
and on each class it is the staged programme with no rest, `staged noRest Φ (Execution.rep Φ bc c)`
of `Staging/StagingBySymbols.lean` (`T_eq_staged`).

**The first stage, on `{b, c}`**, under structural maximality and under closure alike, has exactly
two classes (`first_maximal`, `first_closed`): `δb`, which links `+b(X)` to `−b(0)`, with the
resolvent `[+a(0)]` (`resolvent_δb`), and `δc`, which links `+c(Y)` to `−c(1)`, with the resolvent
`[−a(1)]` (`resolvent_δc`). The literals `+a(0)` and `−a(1)` are not complementary
(`not_complementary_plusA0_minusA1`): they no longer link.

**Structural maximality on all symbols.**

* The direct execution has no class (`direct_maximal`). Every literal of `Φ` has a complementary
  literal, so an accepted interaction links every literal; it then contains an instance of
  `[+a(X), +b(X)]`, whose links force `X = 0`, `X = Y` and `Y = 1` (`not_accepted_direct`).
* The staged execution has exactly two classes, the single instances of `[+a(0)]` and `[−a(1)]`
  (`staged_maximal`, `resolvent_staged_b`, `resolvent_staged_c`): neither literal has a partner,
  so neither is required.

**Closure on all symbols.** The direct execution has no class (`direct_closed`), and neither has
the staged one (`staged_closed`): closure requires `+a(0)` and `−a(1)` because of their symbol,
and they cannot be linked. So under closure the two sides agree.

Any two lists of the classes have the same length (`Execution.ListsClasses.length_eq`), so these
counts are well defined.

Sources. The paper, Section 3.2 (`sec:mechanisms`): "In the constellation [+a(X), +b(X)] ⊎ [−b(0)]
⊎ [−a(Y), +c(Y)] ⊎ [−c(1)], executing {b, c} first leaves [+a(0)] ⊎ [−a(1)], which no longer link,
while executing everything at once gives no class, since the one saturated diagram needs X = 0,
X = Y and Y = 1: this is instantiation". The paper states it for ES2022's saturation, which is
structural maximality here. Of item F16 of the paper's appendix on Lean declarations, the witness
of colour bracketing by instantiation, this module proves the classes of both sides; its reading
as a failure of ES2022's Theorem 3.18 is not stated here. The closure side is
`docs/reconstruction.md`, §4.2, items 1 and 2: closure's requirement depends only on symbols, and
staging by symbols holds under closure; here both sides are empty.
-/

namespace TranscendentalSyntax

namespace Examples

namespace StagingBySymbols

open Interaction Shapes

/-! ## The programme -/

/-- The symbols: `a`, `b` and `c` head literals; `zero` and `one` are the constants `0` and
`1`. -/
inductive Sym where
  | a
  | b
  | c
  | zero
  | one
  deriving DecidableEq, Repr

/-- `+a(X)` -/
def plusAX : Literal Sym := ⟨.pos, .a, .var 0⟩

/-- `+b(X)` -/
def plusBX : Literal Sym := ⟨.pos, .b, .var 0⟩

/-- `−b(0)` -/
def minusB0 : Literal Sym := ⟨.neg, .b, .symbol .zero⟩

/-- `−a(Y)`. The variable `Y` is the variable `0` of its clause: clauses are renamed apart. -/
def minusAY : Literal Sym := ⟨.neg, .a, .var 0⟩

/-- `+c(Y)` -/
def plusCY : Literal Sym := ⟨.pos, .c, .var 0⟩

/-- `−c(1)` -/
def minusC1 : Literal Sym := ⟨.neg, .c, .symbol .one⟩

/-- `+a(0)` -/
def plusA0 : Literal Sym := ⟨.pos, .a, .symbol .zero⟩

/-- `−a(1)` -/
def minusA1 : Literal Sym := ⟨.neg, .a, .symbol .one⟩

/-- The clauses of `Φ`. -/
inductive Cl where
  /-- `[+a(X), +b(X)]` -/
  | ab
  /-- `[−b(0)]` -/
  | b0
  /-- `[−a(Y), +c(Y)]` -/
  | ac
  /-- `[−c(1)]` -/
  | c1
  deriving DecidableEq, Repr

/-- `Φ = [+a(X), +b(X)] + [−b(0)] + [−a(Y), +c(Y)] + [−c(1)]`. -/
def Φ : Cl → Clause Sym
  | .ab => [.literal plusAX, .literal plusBX]
  | .b0 => [.literal minusB0]
  | .ac => [.literal minusAY, .literal plusCY]
  | .c1 => [.literal minusC1]

/-- All symbols. -/
def all : Sym → Prop := fun _ => True

/-- The symbols `b` and `c`, executed first. -/
def bc : Sym → Prop := fun s => s = .b ∨ s = .c

theorem maximal_ne : Completion.maximal ≠ .all := nofun

theorem closed_ne : Completion.closed ≠ .all := nofun

/-! ## Literals -/

theorem complementary_plusAX_minusAY : plusAX.Complementary minusAY :=
  ⟨(fun h => nomatch h), rfl, Term.var, Term.var, rfl⟩

theorem complementary_plusBX_minusB0 : plusBX.Complementary minusB0 :=
  ⟨(fun h => nomatch h), rfl, fun _ => .symbol .zero, Term.var, rfl⟩

theorem complementary_plusCY_minusC1 : plusCY.Complementary minusC1 :=
  ⟨(fun h => nomatch h), rfl, fun _ => .symbol .one, Term.var, rfl⟩

/-- **`+a(0)` is not complementary to `−a(1)`**: the constants `0` and `1` have no common
instance. -/
theorem not_complementary_plusA0_minusA1 : ¬ plusA0.Complementary minusA1 := by
  rintro ⟨-, -, ρ, τ, h⟩
  exact nomatch h

/-- **The literals of `Φ`.** -/
theorem literal_Φ {i : Cl} {k : Nat} {x : Literal Sym} (h : (Φ i)[k]? = some (.literal x)) :
    (i = .ab ∧ k = 0 ∧ x = plusAX) ∨ (i = .ab ∧ k = 1 ∧ x = plusBX) ∨
      (i = .b0 ∧ k = 0 ∧ x = minusB0) ∨ (i = .ac ∧ k = 0 ∧ x = minusAY) ∨
      (i = .ac ∧ k = 1 ∧ x = plusCY) ∨ (i = .c1 ∧ k = 0 ∧ x = minusC1) := by
  cases i <;> rcases k with _ | _ | k <;> simp [Φ] at h <;> subst h <;> simp

/-- **The literals of an interaction over `Φ`.** -/
theorem literal_eq {δ : Interaction Cl} {o : Occurrence} {x : Literal Sym}
    (h : δ.literal Φ o = some x) :
    (δ.instances[o.inst]? = some .ab ∧ o.pos = 0 ∧ x = plusAX) ∨
      (δ.instances[o.inst]? = some .ab ∧ o.pos = 1 ∧ x = plusBX) ∨
      (δ.instances[o.inst]? = some .b0 ∧ o.pos = 0 ∧ x = minusB0) ∨
      (δ.instances[o.inst]? = some .ac ∧ o.pos = 0 ∧ x = minusAY) ∨
      (δ.instances[o.inst]? = some .ac ∧ o.pos = 1 ∧ x = plusCY) ∨
      (δ.instances[o.inst]? = some .c1 ∧ o.pos = 0 ∧ x = minusC1) := by
  obtain ⟨i, hi, hk⟩ := item_eq_some.1 (literal_eq_some.1 h)
  rcases literal_Φ hk with ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ |
    ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩
  · exact Or.inl ⟨hi, h₁, h₂⟩
  · exact Or.inr (Or.inl ⟨hi, h₁, h₂⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hi, h₁, h₂⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, h₁, h₂⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, h₁, h₂⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hi, h₁, h₂⟩))))

theorem literal_at {δ : Interaction Cl} {m : Nat} {i : Cl} (hm : δ.instances[m]? = some i)
    {k : Nat} {x : Literal Sym} (hk : (Φ i)[k]? = some (.literal x)) :
    δ.literal Φ ⟨m, k⟩ = some x :=
  literal_eq_some.2 (item_eq_some.2 ⟨i, hm, hk⟩)

/-- **The partners in `Φ`.** In an admissible interaction, a literal is linked to its
complementary literal: `+a(X)` to `−a(Y)`, `+b(X)` to `−b(0)` and `+c(Y)` to `−c(1)`. -/
theorem partner {A : Sym → Prop} {δ : Interaction Cl} (hadm : δ.Admissible Φ A)
    {o o' : Occurrence} (hl : δ.Linked o o') {x : Literal Sym} (hx : δ.literal Φ o = some x) :
    (x = plusAX ∧ δ.instances[o'.inst]? = some .ac ∧ o'.pos = 0) ∨
      (x = minusAY ∧ δ.instances[o'.inst]? = some .ab ∧ o'.pos = 0) ∨
      (x = plusBX ∧ δ.instances[o'.inst]? = some .b0 ∧ o'.pos = 0) ∨
      (x = minusB0 ∧ δ.instances[o'.inst]? = some .ab ∧ o'.pos = 1) ∨
      (x = plusCY ∧ δ.instances[o'.inst]? = some .c1 ∧ o'.pos = 0) ∨
      (x = minusC1 ∧ δ.instances[o'.inst]? = some .ac ∧ o'.pos = 1) := by
  obtain ⟨a, b, ha, hb, -, hab⟩ := hadm.linked hl
  rw [hx, Option.some.injEq] at ha
  subst ha
  rcases literal_eq hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
    rcases literal_eq hb with ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩ |
      ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩
  all_goals first
    | exact Or.inl ⟨rfl, h₁, h₂⟩
    | exact Or.inr (Or.inl ⟨rfl, h₁, h₂⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, h₁, h₂⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h₁, h₂⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h₁, h₂⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h₁, h₂⟩))))
    | (exfalso; simp [Literal.Complementary, plusAX, plusBX, minusB0, minusAY, plusCY,
        minusC1] at hab)

/-! ## The first stage, on `{b, c}` -/

section First

variable {c : Completion}

/-- Closure and structural maximality on `{b, c}` require the literals with symbol `b` or
`c`. -/
theorem requires_bc (hc : c ≠ .all) {x : Literal Sym}
    (hx : x = plusBX ∨ x = minusB0 ∨ x = plusCY ∨ x = minusC1) : c.Requires Φ bc x := by
  cases c with
  | all => exact absurd rfl hc
  | closed => rcases hx with rfl | rfl | rfl | rfl <;> simp [Completion.Requires, bc, plusBX,
      minusB0, plusCY, minusC1]
  | maximal =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨Or.inl rfl, .b0, 0, minusB0, rfl, complementary_plusBX_minusB0⟩
    · exact ⟨Or.inl rfl, .ab, 1, plusBX, rfl, complementary_plusBX_minusB0.symm⟩
    · exact ⟨Or.inr rfl, .c1, 0, minusC1, rfl, complementary_plusCY_minusC1⟩
    · exact ⟨Or.inr rfl, .ac, 1, plusCY, rfl, complementary_plusCY_minusC1.symm⟩

/-- No completion on `{b, c}` requires a literal with symbol `a`. -/
theorem not_requires_a {x : Literal Sym} (hx : x.symbol = .a) : ¬ c.Requires Φ bc x := by
  have hbc : ¬ bc x.symbol := by
    rw [hx]
    rintro (h | h) <;> exact nomatch h
  cases c with
  | all => exact id
  | closed => exact hbc
  | maximal => exact fun h => hbc h.1

/-- The class that links `+b(X)` to `−b(0)`. -/
def δb : Interaction Cl := pair .ab .b0 1 0

/-- The class that links `+c(Y)` to `−c(1)`. -/
def δc : Interaction Cl := pair .ac .c1 1 0

theorem pair_label {ι : Type} {u v w : ι} {pu pv n : Nat}
    (h : (pair u v pu pv).instances[n]? = some w) : (n = 0 ∧ u = w) ∨ (n = 1 ∧ v = w) := by
  match n, h with
  | 0, h => exact Or.inl ⟨rfl, by simpa [pair] using h⟩
  | 1, h => exact Or.inr ⟨rfl, by simpa [pair] using h⟩
  | _ + 2, h => simp [pair] at h

theorem equations_δb : δb.equations Φ = [(.var (slot 0 0), .symbol .zero)] := rfl

theorem equations_δc : δc.equations Φ = [(.var (slot 0 0), .symbol .one)] := rfl

theorem solvable_δb : δb.Solvable Φ := by
  refine ⟨fun _ => .symbol .zero, ?_⟩
  rw [equations_δb]
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  rfl

theorem solvable_δc : δc.Solvable Φ := by
  refine ⟨fun _ => .symbol .one, ?_⟩
  rw [equations_δc]
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  rfl

theorem accepted_δb : δb.Accepted Φ bc c where
  admissible :=
    { nonempty := by simp [δb, pair]
      complementary := by
        intro l hl
        simp only [δb, pair, List.mem_singleton] at hl
        subst hl
        exact ⟨_, _, rfl, rfl, Or.inl rfl, complementary_plusBX_minusB0⟩
      disjoint := by decide
      connected := by
        intro n hn
        simp only [δb, pair, List.length_cons, List.length_nil] at hn
        match n, hn with
        | 0, _ => exact .refl 0
        | 1, _ => exact .single ⟨_, List.mem_singleton.mpr rfl, Or.inl ⟨rfl, rfl⟩⟩ }
  solvable := solvable_δb
  complete := by
    intro o x hx hreq
    rcases literal_eq hx with ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩ |
        ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩ <;>
      rcases pair_label h₁ with ⟨hn, hw⟩ | ⟨hn, hw⟩
    all_goals first
      | exact absurd hw (by decide)
      | exact absurd hreq (not_requires_a rfl)
      | (rw [Occurrence.eq_mk hn h₂]; decide)

theorem accepted_δc : δc.Accepted Φ bc c where
  admissible :=
    { nonempty := by simp [δc, pair]
      complementary := by
        intro l hl
        simp only [δc, pair, List.mem_singleton] at hl
        subst hl
        exact ⟨_, _, rfl, rfl, Or.inr rfl, complementary_plusCY_minusC1⟩
      disjoint := by decide
      connected := by
        intro n hn
        simp only [δc, pair, List.length_cons, List.length_nil] at hn
        match n, hn with
        | 0, _ => exact .refl 0
        | 1, _ => exact .single ⟨_, List.mem_singleton.mpr rfl, Or.inl ⟨rfl, rfl⟩⟩ }
  solvable := solvable_δc
  complete := by
    intro o x hx hreq
    rcases literal_eq hx with ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩ |
        ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩ <;>
      rcases pair_label h₁ with ⟨hn, hw⟩ | ⟨hn, hw⟩
    all_goals first
      | exact absurd hw (by decide)
      | exact absurd hreq (not_requires_a rfl)
      | (rw [Occurrence.eq_mk hn h₂]; decide)

theorem unlinked_δb : δb.unlinked Φ = [⟨0, 0⟩] := by
  decide

theorem unlinked_δc : δc.unlinked Φ = [⟨0, 0⟩] := by
  decide

/-- **The resolvent of `δb` is `[+a(0)]`.** -/
theorem resolvent_δb : δb.resolvent Φ = [.literal plusA0] := by
  obtain ⟨μ, hμ⟩ := solvable_iff_unifier.mp solvable_δb
  have hX : μ (slot 0 0) = .symbol .zero := by
    have := (unifier_principal hμ).1 _ (by rw [equations_δb]; exact List.mem_singleton_self _)
    simpa using this
  simp only [resolvent, hμ, Option.getD_some, resolventWith, unlinked_δb]
  simp [δb, pair, item, Φ, plusAX, plusA0, Item.rename, Item.subst, Literal.subst, hX]

/-- **The resolvent of `δc` is `[−a(1)]`.** -/
theorem resolvent_δc : δc.resolvent Φ = [.literal minusA1] := by
  obtain ⟨μ, hμ⟩ := solvable_iff_unifier.mp solvable_δc
  have hY : μ (slot 0 0) = .symbol .one := by
    have := (unifier_principal hμ).1 _ (by rw [equations_δc]; exact List.mem_singleton_self _)
    simpa using this
  simp only [resolvent, hμ, Option.getD_some, resolventWith, unlinked_δc]
  simp [δc, pair, item, Φ, minusAY, minusA1, Item.rename, Item.subst, Literal.subst, hY]

/-- The links of the first stage join `+b(X)` to `−b(0)` or `+c(Y)` to `−c(1)`. -/
theorem link_first {δ : Interaction Cl} (hadm : δ.Admissible Φ bc) {l : Link} (hl : l ∈ δ.links) :
    PairLink δ .ab .b0 1 0 l.1 l.2 ∨ PairLink δ .ab .b0 1 0 l.2 l.1 ∨
      PairLink δ .ac .c1 1 0 l.1 l.2 ∨ PairLink δ .ac .c1 1 0 l.2 l.1 := by
  obtain ⟨x, y, hx, hy, hA, -⟩ := hadm.complementary l hl
  rcases partner hadm (Or.inl hl) hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, h₃, h₄⟩ | ⟨rfl, h₃, h₄⟩ |
      ⟨rfl, h₃, h₄⟩ | ⟨rfl, h₃, h₄⟩
  · exact absurd hA (not_requires_a (c := .closed) rfl)
  · exact absurd hA (not_requires_a (c := .closed) rfl)
  · rcases literal_eq hx with ⟨-, -, h⟩ | ⟨h₁, h₂, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ |
      ⟨-, -, h⟩
    all_goals first
      | exact absurd h (by decide)
      | exact Or.inl ⟨h₁, h₂, h₃, h₄⟩
  · rcases literal_eq hx with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨h₁, h₂, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ |
      ⟨-, -, h⟩
    all_goals first
      | exact absurd h (by decide)
      | exact Or.inr (Or.inl ⟨h₃, h₄, h₁, h₂⟩)
  · rcases literal_eq hx with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨h₁, h₂, -⟩ |
      ⟨-, -, h⟩
    all_goals first
      | exact absurd h (by decide)
      | exact Or.inr (Or.inr (Or.inl ⟨h₁, h₂, h₃, h₄⟩))
  · rcases literal_eq hx with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ |
      ⟨h₁, h₂, -⟩
    all_goals first
      | exact absurd h (by decide)
      | exact Or.inr (Or.inr (Or.inr ⟨h₃, h₄, h₁, h₂⟩))

/-- **Every class of the first stage is `δb` or `δc`.** -/
theorem isomorphic_first (hc : c ≠ .all) {δ : Interaction Cl} (h : δ.Accepted Φ bc c) :
    Isomorphic δb δ ∨ Isomorphic δc δ := by
  have hadm := h.admissible
  have h0 : 0 < δ.instances.length := List.length_pos_iff.2 hadm.nonempty
  have hS : ∀ l ∈ δ.links,
      (δ.instances[l.1.inst]? = some .ab ∨ δ.instances[l.1.inst]? = some .b0) ↔
        (δ.instances[l.2.inst]? = some .ab ∨ δ.instances[l.2.inst]? = some .b0) := by
    intro l hl
    rcases link_first hadm hl with ⟨h₁, -, h₂, -⟩ | ⟨h₁, -, h₂, -⟩ | ⟨h₁, -, h₂, -⟩ |
        ⟨h₁, -, h₂, -⟩ <;>
      simp [h₁, h₂]
  by_cases hS0 : δ.instances[0]? = some .ab ∨ δ.instances[0]? = some .b0
  · left
    have hall := fun m (hm : m < δ.instances.length) => mem_of_closed
      (S := fun n => δ.instances[n]? = some .ab ∨ δ.instances[n]? = some .b0) hadm.connected hS h0
      hS0 hm
    refine isomorphic_pair (by decide) hadm.nonempty hall ?_ ?_ hadm.disjoint hadm.connected
    · intro l hl
      rcases link_first hadm hl with hk | hk | hk | hk
      · exact Or.inl hk
      · exact Or.inr hk
      · exfalso
        rcases hall _ (hadm.inst_lt_of_mem_links hl).1 with h' | h' <;>
          rw [hk.1] at h' <;> exact nomatch h'
      · exfalso
        rcases hall _ (hadm.inst_lt_of_mem_links hl).2 with h' | h' <;>
          rw [hk.1] at h' <;> exact nomatch h'
    · intro m
      exact ⟨fun hm => h.complete _ _ (literal_at hm rfl) (requires_bc hc (Or.inl rfl)),
        fun hm => h.complete _ _ (literal_at hm rfl) (requires_bc hc (Or.inr (Or.inl rfl)))⟩
  · right
    have hS' : ∀ l ∈ δ.links,
        ¬ (δ.instances[l.1.inst]? = some .ab ∨ δ.instances[l.1.inst]? = some .b0) ↔
          ¬ (δ.instances[l.2.inst]? = some .ab ∨ δ.instances[l.2.inst]? = some .b0) :=
      fun l hl => not_congr (hS l hl)
    have hall := fun m (hm : m < δ.instances.length) => mem_of_closed
      (S := fun n => ¬ (δ.instances[n]? = some .ab ∨ δ.instances[n]? = some .b0)) hadm.connected
      hS' h0 hS0 hm
    refine isomorphic_pair (by decide) hadm.nonempty ?_ ?_ ?_ hadm.disjoint hadm.connected
    · intro m hm
      obtain ⟨i, hi⟩ : ∃ i, δ.instances[m]? = some i := ⟨_, List.getElem?_eq_getElem hm⟩
      cases i
      · exact absurd (Or.inl hi) (hall m hm)
      · exact absurd (Or.inr hi) (hall m hm)
      · exact Or.inl hi
      · exact Or.inr hi
    · intro l hl
      rcases link_first hadm hl with hk | hk | hk | hk
      · exact absurd (Or.inl hk.1) (hall _ (hadm.inst_lt_of_mem_links hl).1)
      · exact absurd (Or.inl hk.1) (hall _ (hadm.inst_lt_of_mem_links hl).2)
      · exact Or.inl hk
      · exact Or.inr hk
    · intro m
      exact ⟨fun hm => h.complete _ _ (literal_at hm rfl) (requires_bc hc (Or.inr (Or.inr
        (Or.inl rfl)))),
        fun hm => h.complete _ _ (literal_at hm rfl) (requires_bc hc (Or.inr (Or.inr
          (Or.inr rfl))))⟩

theorem not_isomorphic_δb_δc : ¬ Isomorphic δb δc := by
  rintro ⟨e⟩
  have h0 := e.label 0 (by simp [δb, pair])
  simp only [δb, δc, pair, List.getElem?_cons_zero] at h0
  rcases pair_label (u := Cl.ac) (v := Cl.c1) (pu := 1) (pv := 0) h0 with ⟨-, hw⟩ | ⟨-, hw⟩ <;>
    exact nomatch hw

/-- The census of the first stage, for a completion that requires something. -/
theorem first_classes (hc : c ≠ .all) :
    Execution.ListsClasses Φ bc c (fun _ => True) [δb, δc] where
  accepted δ hδ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
    rcases hδ with rfl | rfl
    · exact accepted_δb
    · exact accepted_δc
  resolvent _ _ := trivial
  pairwise := List.pairwise_pair.2 not_isomorphic_δb_δc
  complete δ hδ _ := by
    rcases isomorphic_first hc hδ with h | h
    · exact ⟨δb, List.mem_cons_self .., h.symm⟩
    · exact ⟨δc, by simp, h.symm⟩

end First

/-- **Structural maximality on `{b, c}`: the first stage has exactly two classes, `δb` and
`δc`.** -/
theorem first_maximal : Execution.ListsClasses Φ bc .maximal (fun _ => True) [δb, δc] :=
  first_classes maximal_ne

/-- **Closure on `{b, c}`: the first stage has exactly two classes, `δb` and `δc`.** -/
theorem first_closed : Execution.ListsClasses Φ bc .closed (fun _ => True) [δb, δc] :=
  first_classes closed_ne

/-! ## The direct execution, on all symbols -/

section Direct

variable {c : Completion}

/-- On all symbols, closure and structural maximality require every literal of `Φ`. -/
theorem requires_all (hc : c ≠ .all) {i : Cl} {k : Nat} {x : Literal Sym}
    (hx : (Φ i)[k]? = some (.literal x)) : c.Requires Φ all x := by
  cases c with
  | all => exact absurd rfl hc
  | closed => exact trivial
  | maximal =>
    refine ⟨trivial, ?_⟩
    rcases literal_Φ hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨.ac, 0, minusAY, rfl, complementary_plusAX_minusAY⟩
    · exact ⟨.b0, 0, minusB0, rfl, complementary_plusBX_minusB0⟩
    · exact ⟨.ab, 1, plusBX, rfl, complementary_plusBX_minusB0.symm⟩
    · exact ⟨.ab, 0, plusAX, rfl, complementary_plusAX_minusAY.symm⟩
    · exact ⟨.c1, 0, minusC1, rfl, complementary_plusCY_minusC1⟩
    · exact ⟨.ac, 1, plusCY, rfl, complementary_plusCY_minusC1.symm⟩

/-- **No interaction is accepted on all symbols.** An accepted interaction links every literal,
so it contains an instance of `[+a(X), +b(X)]`; its `+b(X)` is linked to `−b(0)`, its `+a(X)` to
the `−a(Y)` of an instance of `[−a(Y), +c(Y)]`, whose `+c(Y)` is linked to `−c(1)`. The links
need `X = 0`, `X = Y` and `Y = 1`. -/
theorem not_accepted_direct (hc : c ≠ .all) {δ : Interaction Cl} (h : δ.Accepted Φ all c) :
    False := by
  have hadm := h.admissible
  have hlink : ∀ {m : Nat} {i : Cl} {k : Nat} {x : Literal Sym}, δ.instances[m]? = some i →
      (Φ i)[k]? = some (.literal x) → ∃ o', δ.Linked ⟨m, k⟩ o' := fun hm hk =>
    exists_linked_of_mem_endpoints (h.complete _ _ (literal_at hm hk) (requires_all hc hk))
  -- an instance of `[+a(X), +b(X)]`
  have hab : ∀ {m : Nat}, δ.instances[m]? = some Cl.ac →
      ∃ n : Nat, δ.instances[n]? = some Cl.ab := by
    intro m hm
    obtain ⟨o', hl⟩ := hlink (k := 0) (x := minusAY) hm rfl
    rcases partner hadm hl (literal_at hm rfl) with ⟨h', -⟩ | ⟨-, h', -⟩ | ⟨h', -⟩ |
        ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
    all_goals first
      | exact absurd h' (by decide)
      | exact ⟨_, h'⟩
  obtain ⟨n, hn⟩ : ∃ n : Nat, δ.instances[n]? = some Cl.ab := by
    obtain ⟨i, hi⟩ : ∃ i, δ.instances[0]? = some i :=
      ⟨_, List.getElem?_eq_getElem (List.length_pos_iff.2 hadm.nonempty)⟩
    cases i with
    | ab => exact ⟨0, hi⟩
    | b0 =>
      obtain ⟨o', hl⟩ := hlink (k := 0) (x := minusB0) hi rfl
      rcases partner hadm hl (literal_at hi rfl) with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ |
          ⟨-, h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
      all_goals first
        | exact absurd h' (by decide)
        | exact ⟨_, h'⟩
    | ac => exact hab hi
    | c1 =>
      obtain ⟨o', hl⟩ := hlink (k := 0) (x := minusC1) hi rfl
      rcases partner hadm hl (literal_at hi rfl) with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ |
          ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h', -⟩
      all_goals first
        | exact absurd h' (by decide)
        | exact hab h'
  -- the three links
  obtain ⟨o₁, hl₁⟩ := hlink (k := 1) (x := plusBX) hn rfl
  obtain ⟨o₂, hl₂⟩ := hlink (k := 0) (x := plusAX) hn rfl
  have h₁ : δ.literal Φ o₁ = some minusB0 := by
    rcases partner hadm hl₁ (literal_at hn rfl) with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h₃, h₄⟩ |
        ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
    all_goals first
      | exact absurd h' (by decide)
      | (rw [Occurrence.eq_mk rfl h₄]; exact literal_at h₃ rfl)
  obtain ⟨hm₂, h₂⟩ : δ.instances[o₂.inst]? = some .ac ∧ δ.literal Φ o₂ = some minusAY := by
    rcases partner hadm hl₂ (literal_at hn rfl) with ⟨-, h₃, h₄⟩ | ⟨h', -⟩ | ⟨h', -⟩ |
        ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
    all_goals first
      | exact absurd h' (by decide)
      | exact ⟨h₃, by rw [Occurrence.eq_mk rfl h₄]; exact literal_at h₃ rfl⟩
  obtain ⟨o₃, hl₃⟩ := hlink (k := 1) (x := plusCY) hm₂ rfl
  have h₃ : δ.literal Φ o₃ = some minusC1 := by
    rcases partner hadm hl₃ (literal_at hm₂ rfl) with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ |
        ⟨h', -⟩ | ⟨-, h₃, h₄⟩ | ⟨h', -⟩
    all_goals first
      | exact absurd h' (by decide)
      | (rw [Occurrence.eq_mk rfl h₄]; exact literal_at h₃ rfl)
  -- the equations
  obtain ⟨ρ, hρ⟩ := h.solvable
  have e₁ := hl₁.subst_eq (s := .var (slot n 0)) (t := .symbol .zero)
    (by simp [argument, literal_at hn (k := 1) rfl, plusBX, Term.rename])
    (by simp [argument, h₁, minusB0, Term.rename]) hρ
  have e₂ := hl₂.subst_eq (s := .var (slot n 0)) (t := .var (slot o₂.inst 0))
    (by simp [argument, literal_at hn (k := 0) rfl, plusAX, Term.rename])
    (by simp [argument, h₂, minusAY, Term.rename]) hρ
  have e₃ := hl₃.subst_eq (s := .var (slot o₂.inst 0)) (t := .symbol .one)
    (by simp [argument, literal_at hm₂ (k := 1) rfl, plusCY, Term.rename])
    (by simp [argument, h₃, minusC1, Term.rename]) hρ
  simp only [Term.subst_var, Term.subst_symbol] at e₁ e₂ e₃
  have := e₁.symm.trans (e₂.trans e₃)
  exact nomatch this

theorem direct_classes (hc : c ≠ .all) :
    Execution.ListsClasses Φ all c (fun _ => True) [] where
  accepted _ h := nomatch h
  resolvent _ h := nomatch h
  pairwise := List.Pairwise.nil
  complete _ hδ _ := (not_accepted_direct hc hδ).elim

end Direct

/-- **Structural maximality on all symbols: the direct execution has no class.** -/
theorem direct_maximal : Execution.ListsClasses Φ all .maximal (fun _ => True) [] :=
  direct_classes maximal_ne

/-- **Closure on all symbols: the direct execution has no class.** -/
theorem direct_closed : Execution.ListsClasses Φ all .closed (fun _ => True) [] :=
  direct_classes closed_ne

/-! ## The staged execution -/

section Staged

variable {c : Completion}

/-- **Staging by symbols.** The programme of the second stage: for each class of the first stage,
on `{b, c}`, the resolvent of its representative. -/
noncomputable abbrev T (c : Completion) : Execution Φ bc c → Clause Sym :=
  fun κ => (Execution.rep Φ bc c κ).resolvent Φ

/-- **`T` is the staged programme with no rest**, on each class of the first stage. -/
theorem T_eq_staged (κ : Execution Φ bc c) :
    T c κ = Staging.staged Staging.noRest Φ (Execution.rep Φ bc c) (.inr κ) :=
  rfl

/-- The class of `δb`. -/
noncomputable def κb (c : Completion) : Execution Φ bc c :=
  Execution.mk Φ bc c δb accepted_δb

/-- The class of `δc`. -/
noncomputable def κc (c : Completion) : Execution Φ bc c :=
  Execution.mk Φ bc c δc accepted_δc

theorem eq_κb_or_κc (hc : c ≠ .all) (κ : Execution Φ bc c) : κ = κb c ∨ κ = κc c := by
  rcases isomorphic_first hc (Execution.rep_accepted Φ bc c κ) with h | h
  · exact Or.inl (Execution.eq_mk_of_isomorphic accepted_δb h.symm)
  · exact Or.inr (Execution.eq_mk_of_isomorphic accepted_δc h.symm)

theorem κb_ne_κc : κb c ≠ κc c := fun h =>
  not_isomorphic_δb_δc ((Execution.mk_eq_mk_iff _ _).1 h)

/-- **The staged clause of `δb` is `[+a(0)]`.** -/
theorem T_κb : T c (κb c) = [.literal plusA0] := by
  obtain ⟨e⟩ := Execution.isomorphic_rep Φ bc c δb accepted_δb
  have hv := e.resolvent_variant Φ
  rw [resolvent_δb] at hv
  exact Clause.eq_of_variant_singleton
    (fun x hx ρ => by rw [List.mem_singleton] at hx; subst hx; rfl) hv.symm

/-- **The staged clause of `δc` is `[−a(1)]`.** -/
theorem T_κc : T c (κc c) = [.literal minusA1] := by
  obtain ⟨e⟩ := Execution.isomorphic_rep Φ bc c δc accepted_δc
  have hv := e.resolvent_variant Φ
  rw [resolvent_δc] at hv
  exact Clause.eq_of_variant_singleton
    (fun x hx ρ => by rw [List.mem_singleton] at hx; subst hx; rfl) hv.symm

/-- The literals of the staged programme are `+a(0)` and `−a(1)`. -/
theorem staged_literal (hc : c ≠ .all) {κ : Execution Φ bc c} {k : Nat} {x : Literal Sym}
    (h : (T c κ)[k]? = some (.literal x)) : x = plusA0 ∨ x = minusA1 := by
  rcases eq_κb_or_κc hc κ with rfl | rfl
  · rw [T_κb] at h
    rcases k with _ | k <;> simp at h
    exact Or.inl h.symm
  · rw [T_κc] at h
    rcases k with _ | k <;> simp at h
    exact Or.inr h.symm

theorem staged_not_complementary (hc : c ≠ .all) {κ κ' : Execution Φ bc c} {k k' : Nat}
    {x y : Literal Sym} (hx : (T c κ)[k]? = some (.literal x))
    (hy : (T c κ')[k']? = some (.literal y)) : ¬ x.Complementary y := by
  rcases staged_literal hc hx with rfl | rfl <;> rcases staged_literal hc hy with rfl | rfl
  · exact fun h => h.1 rfl
  · exact not_complementary_plusA0_minusA1
  · exact fun h => not_complementary_plusA0_minusA1 h.symm
  · exact fun h => h.1 rfl

/-- **Every admissible staged interaction is a single instance**: no two literals of the staged
programme are complementary. -/
theorem staged_eq_single (hc : c ≠ .all) {C : Sym → Prop} {ε : Interaction (Execution Φ bc c)}
    (hε : ε.Admissible (T c) C) : ∃ κ, ε = single κ :=
  hε.eq_single (hε.links_eq_nil fun _ _ _ _ _ _ hx hy _ => staged_not_complementary hc hx hy)

end Staged

/-- **Structural maximality on all symbols: the staged execution has exactly two classes**, the
single instances of `[+a(0)]` and `[−a(1)]`. -/
theorem staged_maximal :
    Execution.ListsClasses (T .maximal) all .maximal (fun _ => True)
      [single (κb .maximal), single (κc .maximal)] where
  accepted ε hε := by
    have hε' : ∃ κ, ε = single κ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hε
      rcases hε with rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨κ, rfl⟩ := hε'
    refine single_accepted fun k x hx hreq => ?_
    obtain ⟨-, κ', k', y, hy, hxy⟩ := hreq
    exact staged_not_complementary maximal_ne hx hy hxy
  resolvent _ _ := trivial
  pairwise := List.pairwise_pair.2 fun h =>
    κb_ne_κc (isomorphic_single_iff.1 h)
  complete ε hε _ := by
    obtain ⟨κ, rfl⟩ := staged_eq_single maximal_ne hε.admissible
    rcases eq_κb_or_κc maximal_ne κ with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., Isomorphic.refl _⟩
    · exact ⟨_, by simp, Isomorphic.refl _⟩

theorem resolvent_staged_b :
    (single (κb .maximal)).resolvent (T .maximal) = [.literal plusA0] := by
  rw [resolvent_single_of_ground] <;> rw [T_κb]
  intro x hx ρ
  rw [List.mem_singleton] at hx
  subst hx
  rfl

theorem resolvent_staged_c :
    (single (κc .maximal)).resolvent (T .maximal) = [.literal minusA1] := by
  rw [resolvent_single_of_ground] <;> rw [T_κc]
  intro x hx ρ
  rw [List.mem_singleton] at hx
  subst hx
  rfl

/-- **Closure on all symbols: the staged execution has no class.** Closure requires `+a(0)` and
`−a(1)`, which cannot be linked. -/
theorem staged_closed : Execution.ListsClasses (T .closed) all .closed (fun _ => True) [] where
  accepted _ h := nomatch h
  resolvent _ h := nomatch h
  pairwise := List.Pairwise.nil
  complete ε hε _ := by
    exfalso
    obtain ⟨κ, rfl⟩ := staged_eq_single closed_ne hε.admissible
    obtain ⟨x, hx⟩ : ∃ x, (T .closed κ)[0]? = some (.literal x) := by
      rcases eq_κb_or_κc closed_ne κ with rfl | rfl
      · exact ⟨plusA0, by rw [T_κb]; rfl⟩
      · exact ⟨minusA1, by rw [T_κc]; rfl⟩
    have := hε.complete ⟨0, 0⟩ x (literal_eq_some.2 (item_eq_some.2 ⟨κ, rfl, hx⟩)) trivial
    simp [single, endpoints] at this

end StagingBySymbols

end Examples

end TranscendentalSyntax
