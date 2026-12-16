import TranscendentalSyntax.Staging.Staging
import TranscendentalSyntax.Execution.Maximality
import TranscendentalSyntax.Examples.Tools.Shapes

/-!
# Lost eligibility by instantiation

The paper's instantiation example. The clauses executed first are

  `Ψ = [−c(X), +e(X)] + [+c(a)]`,

and the clauses kept for the second stage are `Ψ' = [−e(b)] + [d]`, where `a`, `b` and `d` are
constants, `d` a term item. The first stage has one class, the link of `−c(X)` to `+c(a)`, solved by
`X ↦ a`, with the resolvent `[+e(a)]`.

**Structural maximality, on all symbols.**

* The first stage has exactly one class, `δ₁` (`first_maximal`), with the resolvent `[+e(a)]`
  (`resolvent_δ₁`).
* The direct programme `Ψ' + Ψ` has exactly one class, the single instance of `[d]`
  (`direct_maximal`, `resolvent_direct_d`). In the direct programme `+e(X)` is complementary to
  `−e(b)` (`complementary_plusE_minusEb`), so an accepted interaction must link both literals of an
  instance of `[−c(X), +e(X)]`, which sets `X` to `a` and to `b`; and `[−e(b)]` and `[+c(a)]` can
  only be linked to such an instance.
* The staged programme, `Ψ'` and the resolvent `[+e(a)]` of the first stage's class, has exactly
  three classes, the single instances of `[+e(a)]`, `[−e(b)]` and `[d]` (`staged_maximal`,
  `resolvent_staged_piece`, `resolvent_staged_eb`, `resolvent_staged_d`): `+e(a)` is not
  complementary to `−e(b)` (`not_complementary_plusEa_minusEb`), so neither literal is required.

So staging loses the requirement on `+e(…)` and `−e(b)`: one class directly, three staged. Any two
lists of the classes have the same length (`Execution.ListsClasses.length_eq`), so these counts are
well defined.

**Closure, first on `{c}`, then on `{c, e}`.** The symbol `c` occurs only in `Ψ`.

* The first stage has exactly one class, `δ₁` again (`first_closed`).
* The direct programme has exactly one class, the single instance of `[d]` (`direct_closed`).
* The staged programme has exactly one class, the single instance of `[d]` (`staged_closed`):
  closure requires `+e(a)` and `−e(b)` because of their symbol, whether or not they have a
  partner.

So under closure the two sides agree.

Sources. The paper's Example 3.5, item 3 (`ex:eligibility`, *Instantiation*): "Ψ = [−c(X), +e(X)] ⊎
[+c(a)] and Ψ' = [−e(b)] ⊎ [d]. The class of Ψ is [−c(X), +e(X)] ⋈_c [+c(a)], solved by X ↦ a, so
Ex(Ψ) = [+e(a)], which is not dual to −e(b), and S = {[+e(a)], [−e(b)], [d]}. […] Hence no class
contains that star, [−e(b)] is never saturated, and U = {[d]}", and Table 4 (`tab:irredundance`),
row 4. Of item F12 of the paper's appendix on Lean declarations, this module proves the counts
(`U` has exactly one class and `S` does not: `direct_maximal`, `staged_maximal`); its reading as a
failure of ES2022's Corollary 5.22 is not stated here. The paper states the example for ES2022's
saturation, which is structural maximality here; its staging executes the first stage on all
symbols. The closure side is `docs/reconstruction.md`,
§4.2, item 1: closure's requirement depends only on symbols and survives staging, while structural
maximality's is recomputed on resolvents and shrinks, here by instantiation.
-/

namespace TranscendentalSyntax

namespace Examples

namespace Eligibility

open Interaction Staging Shapes

/-! ## The programmes -/

/-- The symbols: `c` and `e` head literals; `a`, `b` and `d` are constants. -/
inductive Sym where
  | a
  | b
  | c
  | d
  | e
  deriving DecidableEq, Repr

/-- The clauses executed first. -/
inductive First where
  /-- `[−c(X), +e(X)]` -/
  | ce
  /-- `[+c(a)]` -/
  | ca
  deriving DecidableEq, Repr

/-- The clauses kept for the second stage. -/
inductive Rest where
  /-- `[−e(b)]` -/
  | eb
  /-- `[d]` -/
  | d
  deriving DecidableEq, Repr

/-- `−c(X)` -/
def minusC : Literal Sym := ⟨.neg, .c, .var 0⟩

/-- `+e(X)` -/
def plusE : Literal Sym := ⟨.pos, .e, .var 0⟩

/-- `+c(a)` -/
def plusCa : Literal Sym := ⟨.pos, .c, .symbol .a⟩

/-- `−e(b)` -/
def minusEb : Literal Sym := ⟨.neg, .e, .symbol .b⟩

/-- `+e(a)` -/
def plusEa : Literal Sym := ⟨.pos, .e, .symbol .a⟩

/-- The clauses executed first, `Ψ = [−c(X), +e(X)] + [+c(a)]`. -/
def Ψ : First → Clause Sym
  | .ce => [.literal minusC, .literal plusE]
  | .ca => [.literal plusCa]

/-- The clauses kept for the second stage, `Ψ' = [−e(b)] + [d]`. -/
def Ψ' : Rest → Clause Sym
  | .eb => [.literal minusEb]
  | .d => [.term (.symbol .d)]

/-- All symbols. -/
def all : Sym → Prop := fun _ => True

/-- The symbol `c` alone, executed first under closure. -/
def onlyC : Sym → Prop := (· = .c)

/-- The symbols `c` and `e`, executed in the second stage under closure. -/
def cAndE : Sym → Prop := fun s => s = .c ∨ s = .e

/-! ## Complementary literals -/

theorem complementary_minusC_plusCa : minusC.Complementary plusCa :=
  ⟨(fun h => nomatch h), rfl, fun _ => .symbol .a, Term.var, rfl⟩

theorem complementary_plusE_minusEb : plusE.Complementary minusEb :=
  ⟨(fun h => nomatch h), rfl, fun _ => .symbol .b, Term.var, rfl⟩

/-- **`+e(a)` is not complementary to `−e(b)`**: the arguments `a` and `b` have no common
instance. -/
theorem not_complementary_plusEa_minusEb : ¬ plusEa.Complementary minusEb := by
  rintro ⟨-, -, ρ, τ, h⟩
  exact nomatch h

/-! ## The first stage -/

/-- **The literals of `Ψ`.** -/
theorem first_literal {i : First} {k : Nat} {x : Literal Sym}
    (h : (Ψ i)[k]? = some (.literal x)) :
    (i = .ce ∧ k = 0 ∧ x = minusC) ∨ (i = .ce ∧ k = 1 ∧ x = plusE) ∨
      (i = .ca ∧ k = 0 ∧ x = plusCa) := by
  cases i <;> rcases k with _ | _ | k <;> simp [Ψ] at h <;> subst h <;> simp

/-- **The literals of an interaction over `Ψ`.** -/
theorem literal_first {δ : Interaction First} {o : Occurrence} {x : Literal Sym}
    (h : δ.literal Ψ o = some x) :
    (δ.instances[o.inst]? = some .ce ∧ o.pos = 0 ∧ x = minusC) ∨
      (δ.instances[o.inst]? = some .ce ∧ o.pos = 1 ∧ x = plusE) ∨
      (δ.instances[o.inst]? = some .ca ∧ o.pos = 0 ∧ x = plusCa) := by
  obtain ⟨i, hi, hk⟩ := item_eq_some.1 (literal_eq_some.1 h)
  rcases first_literal hk with ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩
  · exact Or.inl ⟨hi, h₁, h₂⟩
  · exact Or.inr (Or.inl ⟨hi, h₁, h₂⟩)
  · exact Or.inr (Or.inr ⟨hi, h₁, h₂⟩)

/-- `+e(X)` has no complementary literal in `Ψ`. -/
theorem not_hasPartner_plusE : ¬ HasPartner Ψ plusE := by
  rintro ⟨i, k, y, hy, hc⟩
  rcases first_literal hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
    simp [Literal.Complementary, plusE, minusC, plusCa] at hc

/-- **Closure and structural maximality on symbols containing `c` require `−c(X)` and
`+c(a)`.** -/
theorem requires_first {A : Sym → Prop} (hA : A .c) {c : Completion} (hc : c ≠ .all) :
    c.Requires Ψ A minusC ∧ c.Requires Ψ A plusCa := by
  cases c with
  | all => exact absurd rfl hc
  | closed => exact ⟨hA, hA⟩
  | maximal =>
    exact ⟨⟨hA, .ca, 0, plusCa, rfl, complementary_minusC_plusCa⟩,
      ⟨hA, .ce, 0, minusC, rfl, complementary_minusC_plusCa.symm⟩⟩

/-- **The class of the first stage**: `−c(X)` in `[−c(X), +e(X)]` linked to `+c(a)`. -/
def δ₁ : Interaction First :=
  pair .ce .ca 0 0

theorem equations_δ₁ : δ₁.equations Ψ = [(.var (slot 0 0), .symbol .a)] := rfl

theorem solvable_δ₁ : δ₁.Solvable Ψ := by
  refine ⟨fun _ => .symbol .a, ?_⟩
  rw [equations_δ₁]
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  rfl

/-- `δ₁` is accepted on symbols containing `c`, for a completion that does not require
`+e(X)`. -/
theorem accepted_δ₁ {A : Sym → Prop} (hA : A .c) {c : Completion}
    (hreq : ¬ c.Requires Ψ A plusE) : δ₁.Accepted Ψ A c where
  admissible :=
    { nonempty := by simp [δ₁, pair]
      complementary := by
        intro l hl
        simp only [δ₁, pair, List.mem_singleton] at hl
        subst hl
        exact ⟨_, _, rfl, rfl, hA, complementary_minusC_plusCa⟩
      disjoint := by decide
      connected := by
        intro n hn
        simp only [δ₁, pair, List.length_cons, List.length_nil] at hn
        match n, hn with
        | 0, _ => exact .refl 0
        | 1, _ => exact .single ⟨_, List.mem_singleton.mpr rfl, Or.inl ⟨rfl, rfl⟩⟩ }
  solvable := solvable_δ₁
  complete := by
    intro o x hx hx'
    rcases literal_first hx with ⟨h₁, h₂, -⟩ | ⟨-, -, rfl⟩ | ⟨h₁, h₂, -⟩
    · rcases o with ⟨n, p⟩
      simp only at h₂
      subst h₂
      match n, h₁ with
      | 0, _ => decide
      | 1, h₁ => simp [δ₁, pair] at h₁
      | _ + 2, h₁ => simp [δ₁, pair] at h₁
    · exact absurd hx' hreq
    · rcases o with ⟨n, p⟩
      simp only at h₂
      subst h₂
      match n, h₁ with
      | 0, h₁ => simp [δ₁, pair] at h₁
      | 1, _ => decide
      | _ + 2, h₁ => simp [δ₁, pair] at h₁

theorem unlinked_δ₁ : δ₁.unlinked Ψ = [⟨0, 1⟩] := by
  decide

/-- **The resolvent of `δ₁` is `[+e(a)]`.** -/
theorem resolvent_δ₁ : δ₁.resolvent Ψ = [.literal plusEa] := by
  obtain ⟨μ, hμ⟩ := solvable_iff_unifier.mp solvable_δ₁
  have hX : μ (slot 0 0) = .symbol .a := by
    have := (unifier_principal hμ).1 _ (by rw [equations_δ₁]; exact List.mem_singleton_self _)
    simpa using this
  simp only [resolvent, hμ, Option.getD_some, resolventWith, unlinked_δ₁]
  simp [δ₁, pair, item, Ψ, plusE, plusEa, Item.rename, Item.subst, Literal.subst, hX]

/-- **Accepted interactions over `Ψ` are isomorphic to `δ₁`** when `−c(X)` and `+c(a)` are
required. -/
theorem isomorphic_δ₁ {A : Sym → Prop} {c : Completion} (hreq : c.Requires Ψ A minusC)
    (hreq' : c.Requires Ψ A plusCa) {δ : Interaction First} (h : δ.Accepted Ψ A c) :
    Isomorphic δ₁ δ := by
  have hadm := h.admissible
  refine isomorphic_pair (by decide) hadm.nonempty ?_ ?_ ?_ hadm.disjoint hadm.connected
  · intro m hm
    obtain ⟨s, hs⟩ : ∃ s, δ.instances[m]? = some s := ⟨_, List.getElem?_eq_getElem hm⟩
    cases s
    · exact Or.inl hs
    · exact Or.inr hs
  · intro l hl
    obtain ⟨x, y, hx, hy, -, hxy⟩ := hadm.complementary l hl
    rcases literal_first hx with ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩ <;>
      rcases literal_first hy with ⟨h₃, h₄, rfl⟩ | ⟨h₃, h₄, rfl⟩ | ⟨h₃, h₄, rfl⟩
    all_goals first
      | exact Or.inl ⟨h₁, h₂, h₃, h₄⟩
      | exact Or.inr ⟨h₃, h₄, h₁, h₂⟩
      | (exfalso; simp [Literal.Complementary, minusC, plusE, plusCa] at hxy)
  · intro m
    constructor
    · intro hm
      exact h.complete _ minusC (by simp [literal, item, hm, Ψ]) hreq
    · intro hm
      exact h.complete _ plusCa (by simp [literal, item, hm, Ψ]) hreq'

/-- The census of the first stage, from a completion that requires `−c(X)` and `+c(a)` but not
`+e(X)`. -/
theorem first_classes {A : Sym → Prop} (hA : A .c) {c : Completion} (hc : c ≠ .all)
    (hreq : ¬ c.Requires Ψ A plusE) : Execution.ListsClasses Ψ A c (fun _ => True) [δ₁] where
  accepted δ hδ := by
    rw [List.mem_singleton] at hδ
    subst hδ
    exact accepted_δ₁ hA hreq
  resolvent _ _ := trivial
  pairwise := List.pairwise_singleton _ _
  complete δ hδ _ :=
    ⟨δ₁, List.mem_singleton_self _,
      (isomorphic_δ₁ (requires_first hA hc).1 (requires_first hA hc).2 hδ).symm⟩

/-- **Structural maximality on all symbols: the first stage has exactly one class, `δ₁`.** -/
theorem first_maximal : Execution.ListsClasses Ψ all .maximal (fun _ => True) [δ₁] :=
  first_classes trivial (by decide) fun h => not_hasPartner_plusE h.2

/-- **Closure on `{c}`: the first stage has exactly one class, `δ₁`.** -/
theorem first_closed : Execution.ListsClasses Ψ onlyC .closed (fun _ => True) [δ₁] :=
  first_classes (A := onlyC) (c := .closed) rfl (by decide) fun h =>
    absurd (show Sym.e = Sym.c from h) (by decide)

/-- Every class of the first stage has the resolvent `[+e(a)]`. -/
theorem resolvent_rep {A : Sym → Prop} {c : Completion}
    (h : Execution.ListsClasses Ψ A c (fun _ => True) [δ₁]) (κ : Execution Ψ A c) :
    (Execution.rep Ψ A c κ).resolvent Ψ = [.literal plusEa] := by
  have hacc := Execution.rep_accepted Ψ A c κ
  obtain ⟨δ', hδ', ⟨e⟩⟩ := h.complete _ hacc trivial
  rw [List.mem_singleton] at hδ'
  subst hδ'
  have hv := e.resolvent_variant Ψ
  rw [resolvent_δ₁] at hv
  exact Clause.eq_of_variant_singleton
    (fun x hx ρ => by rw [List.mem_singleton] at hx; subst hx; rfl) hv

/-! ## The direct programme -/

/-- **The literals of the direct programme.** -/
theorem literal_direct {δ : Interaction (Rest ⊕ First)} {o : Occurrence} {x : Literal Sym}
    (h : δ.literal (direct Ψ' Ψ) o = some x) :
    (δ.instances[o.inst]? = some (.inl .eb) ∧ o.pos = 0 ∧ x = minusEb) ∨
      (δ.instances[o.inst]? = some (.inr .ce) ∧ o.pos = 0 ∧ x = minusC) ∨
      (δ.instances[o.inst]? = some (.inr .ce) ∧ o.pos = 1 ∧ x = plusE) ∨
      (δ.instances[o.inst]? = some (.inr .ca) ∧ o.pos = 0 ∧ x = plusCa) := by
  obtain ⟨i, hi, hk⟩ := item_eq_some.1 (literal_eq_some.1 h)
  rcases o with ⟨n, p⟩
  rcases i with j | i
  · cases j <;> rcases p with _ | p <;> simp [direct, Ψ'] at hk
    exact Or.inl ⟨hi, rfl, hk.symm⟩
  · rcases first_literal hk with ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩
    · exact Or.inr (Or.inl ⟨hi, h₁, h₂⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hi, h₁, h₂⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hi, h₁, h₂⟩))

/-- The completions considered for the direct programme require all its literals. -/
def RequiresAll (C : Sym → Prop) (c : Completion) : Prop :=
  ∀ x, x = minusEb ∨ x = minusC ∨ x = plusE ∨ x = plusCa → c.Requires (direct Ψ' Ψ) C x

theorem requiresAll_maximal : RequiresAll all .maximal := by
  rintro x (rfl | rfl | rfl | rfl)
  · exact ⟨trivial, .inr .ce, 1, plusE, rfl, complementary_plusE_minusEb.symm⟩
  · exact ⟨trivial, .inr .ca, 0, plusCa, rfl, complementary_minusC_plusCa⟩
  · exact ⟨trivial, .inl .eb, 0, minusEb, rfl, complementary_plusE_minusEb⟩
  · exact ⟨trivial, .inr .ce, 0, minusC, rfl, complementary_minusC_plusCa.symm⟩

theorem requiresAll_closed : RequiresAll cAndE .closed := by
  rintro x (rfl | rfl | rfl | rfl)
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

section Direct

variable {C : Sym → Prop} {c : Completion} {δ : Interaction (Rest ⊕ First)}

/-- In an accepted interaction, a required literal is linked to a literal complementary to it. -/
theorem exists_partner (h : δ.Accepted (direct Ψ' Ψ) C c) {o : Occurrence} {x : Literal Sym}
    (hx : δ.literal (direct Ψ' Ψ) o = some x) (hreq : c.Requires (direct Ψ' Ψ) C x) :
    ∃ o' y, δ.Linked o o' ∧ δ.literal (direct Ψ' Ψ) o' = some y ∧ x.Complementary y := by
  obtain ⟨o', hl⟩ := exists_linked_of_mem_endpoints (h.complete o x hx hreq)
  obtain ⟨x', y, hx', hy, -, hxy⟩ := Admissible.linked h.admissible hl
  rw [hx, Option.some.injEq] at hx'
  subst hx'
  exact ⟨o', y, hl, hy, hxy⟩

/-- **No accepted interaction over the direct programme has an instance of
`[−c(X), +e(X)]`**: its literals would be linked to `+c(a)` and to `−e(b)`, setting `X` to `a`
and to `b`. -/
theorem no_ce (hall : RequiresAll C c) (h : δ.Accepted (direct Ψ' Ψ) C c) {m : Nat}
    (hm : δ.instances[m]? = some (.inr .ce)) : False := by
  obtain ⟨ρ, hρ⟩ := h.solvable
  obtain ⟨o₁, y₁, hl₁, hy₁, hc₁⟩ := exists_partner h (o := ⟨m, 0⟩)
    (by simp [literal, item, hm, direct, Ψ]) (hall _ (Or.inr (Or.inl rfl)))
  obtain ⟨o₂, y₂, hl₂, hy₂, hc₂⟩ := exists_partner h (o := ⟨m, 1⟩)
    (by simp [literal, item, hm, direct, Ψ]) (hall _ (Or.inr (Or.inr (Or.inl rfl))))
  have ha : ρ (slot m 0) = .symbol .a := by
    rcases literal_direct hy₁ with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · simp [Literal.Complementary, minusC, minusEb] at hc₁
    · simp [Literal.Complementary, minusC] at hc₁
    · simp [Literal.Complementary, minusC, plusE] at hc₁
    · have := Linked.subst_eq hl₁ (s := .var (slot m 0)) (t := .symbol .a)
        (by simp [argument, literal, item, hm, direct, Ψ, minusC, Term.rename])
        (by simp [argument, hy₁, plusCa, Term.rename]) hρ
      simpa using this
  have hb : ρ (slot m 0) = .symbol .b := by
    rcases literal_direct hy₂ with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · have := Linked.subst_eq hl₂ (s := .var (slot m 0)) (t := .symbol .b)
        (by simp [argument, literal, item, hm, direct, Ψ, plusE, Term.rename])
        (by simp [argument, hy₂, minusEb, Term.rename]) hρ
      simpa using this
    · simp [Literal.Complementary, plusE, minusC] at hc₂
    · simp [Literal.Complementary, plusE] at hc₂
    · simp [Literal.Complementary, plusE, plusCa] at hc₂
  rw [ha] at hb
  exact nomatch hb

/-- **An accepted interaction over the direct programme has only instances of `[d]`.** -/
theorem only_d (hall : RequiresAll C c) (h : δ.Accepted (direct Ψ' Ψ) C c) {m : Nat}
    {s : Rest ⊕ First} (hm : δ.instances[m]? = some s) : s = .inl .d := by
  rcases s with j | i
  · cases j
    · obtain ⟨o', y, -, hy, hc⟩ := exists_partner h (o := ⟨m, 0⟩)
        (by simp [literal, item, hm, direct, Ψ']) (hall _ (Or.inl rfl))
      rcases literal_direct hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨h₁, -, rfl⟩ | ⟨-, -, rfl⟩
      · simp [Literal.Complementary, minusEb] at hc
      · simp [Literal.Complementary, minusEb, minusC] at hc
      · exact (no_ce hall h h₁).elim
      · simp [Literal.Complementary, minusEb, plusCa] at hc
    · rfl
  · cases i
    · exact (no_ce hall h hm).elim
    · obtain ⟨o', y, -, hy, hc⟩ := exists_partner h (o := ⟨m, 0⟩)
        (by simp [literal, item, hm, direct, Ψ]) (hall _ (Or.inr (Or.inr (Or.inr rfl))))
      rcases literal_direct hy with ⟨-, -, rfl⟩ | ⟨h₁, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      · simp [Literal.Complementary, plusCa, minusEb] at hc
      · exact (no_ce hall h h₁).elim
      · simp [Literal.Complementary, plusCa, plusE] at hc
      · simp [Literal.Complementary, plusCa] at hc

/-- **Every accepted interaction over the direct programme is the single instance of `[d]`.** -/
theorem eq_single_d (hall : RequiresAll C c) (h : δ.Accepted (direct Ψ' Ψ) C c) :
    δ = single (.inl .d) := by
  have hl : δ.links = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun l hl => ?_
    obtain ⟨x, -, hx, -, -, -⟩ := h.admissible.complementary l hl
    rcases literal_direct hx with ⟨h₁, -, -⟩ | ⟨h₁, -, -⟩ | ⟨h₁, -, -⟩ | ⟨h₁, -, -⟩ <;>
      exact nomatch only_d hall h h₁
  obtain ⟨s, rfl⟩ := h.admissible.eq_single hl
  rw [only_d hall h (m := 0) rfl]

theorem direct_classes (hall : RequiresAll C c) :
    Execution.ListsClasses (direct Ψ' Ψ) C c (fun _ => True) [single (.inl .d)] where
  accepted δ hδ := by
    rw [List.mem_singleton] at hδ
    subst hδ
    refine single_accepted fun k x hx => ?_
    rcases k with _ | k <;> simp [direct, Ψ'] at hx
  resolvent _ _ := trivial
  pairwise := List.pairwise_singleton _ _
  complete δ hδ _ :=
    ⟨_, List.mem_singleton_self _, by rw [eq_single_d hall hδ]; exact Isomorphic.refl _⟩

end Direct

/-- **Structural maximality on all symbols: the direct programme has exactly one class**, the
single instance of `[d]`. -/
theorem direct_maximal :
    Execution.ListsClasses (direct Ψ' Ψ) all .maximal (fun _ => True) [single (.inl .d)] :=
  direct_classes requiresAll_maximal

/-- **Closure on `{c, e}`: the direct programme has exactly one class**, the single instance of
`[d]`. -/
theorem direct_closed :
    Execution.ListsClasses (direct Ψ' Ψ) cAndE .closed (fun _ => True) [single (.inl .d)] :=
  direct_classes requiresAll_closed

theorem resolvent_direct_d : (single (.inl .d) : Interaction (Rest ⊕ First)).resolvent
    (direct Ψ' Ψ) = [.term (.symbol .d)] :=
  resolvent_single_of_ground fun x hx ρ => by
    simp only [direct, Sum.elim_inl, Ψ', List.mem_singleton] at hx
    subst hx
    rfl

/-! ## The staged programme -/

section Staged

variable {A : Sym → Prop} {c : Completion}

/-- The staged programme: `Ψ'` and the resolvent of each class of the first stage. -/
noncomputable abbrev S (A : Sym → Prop) (c : Completion) :
    Rest ⊕ Execution Ψ A c → Clause Sym :=
  staged Ψ' Ψ (Execution.rep Ψ A c)

theorem staged_piece (h : Execution.ListsClasses Ψ A c (fun _ => True) [δ₁])
    (κ : Execution Ψ A c) : S A c (.inr κ) = [.literal plusEa] :=
  resolvent_rep h κ

/-- **The literals of the staged programme**: `−e(b)` and `+e(a)`. -/
theorem staged_literal (h : Execution.ListsClasses Ψ A c (fun _ => True) [δ₁])
    {s : Rest ⊕ Execution Ψ A c} {k : Nat} {x : Literal Sym}
    (hx : (S A c s)[k]? = some (.literal x)) : x = minusEb ∨ x = plusEa := by
  rcases s with j | κ
  · cases j <;> rcases k with _ | k <;> simp [S, staged, Ψ'] at hx
    exact Or.inl hx.symm
  · rw [staged_piece h κ] at hx
    rcases k with _ | k <;> simp at hx
    exact Or.inr hx.symm

/-- **No two literals of the staged programme are complementary.** -/
theorem staged_not_complementary (h : Execution.ListsClasses Ψ A c (fun _ => True) [δ₁])
    {s s' : Rest ⊕ Execution Ψ A c} {k k' : Nat} {x y : Literal Sym}
    (hx : (S A c s)[k]? = some (.literal x)) (hy : (S A c s')[k']? = some (.literal y)) :
    ¬ x.Complementary y := by
  rcases staged_literal h hx with rfl | rfl <;> rcases staged_literal h hy with rfl | rfl
  · exact fun hc => hc.1 rfl
  · exact fun hc => not_complementary_plusEa_minusEb hc.symm
  · exact not_complementary_plusEa_minusEb
  · exact fun hc => hc.1 rfl

/-- **Every admissible interaction over the staged programme is a single instance.** -/
theorem staged_eq_single (h : Execution.ListsClasses Ψ A c (fun _ => True) [δ₁])
    {C : Sym → Prop} {ε : Interaction (Rest ⊕ Execution Ψ A c)} (hε : ε.Admissible (S A c) C) :
    ∃ s, ε = single s :=
  hε.eq_single (hε.links_eq_nil fun _ _ _ _ _ _ hx hy _ => staged_not_complementary h hx hy)

end Staged

/-- The class `δ₁` of the first stage under structural maximality on all symbols. -/
noncomputable def κMax : Execution Ψ all .maximal :=
  Execution.mk Ψ all .maximal δ₁ (first_maximal.accepted δ₁ (List.mem_singleton_self _))

/-- The class `δ₁` of the first stage under closure on `{c}`. -/
noncomputable def κClosed : Execution Ψ onlyC .closed :=
  Execution.mk Ψ onlyC .closed δ₁ (first_closed.accepted δ₁ (List.mem_singleton_self _))

/-- **Structural maximality on all symbols: the staged programme has exactly three classes**, the
single instances of `[+e(a)]`, `[−e(b)]` and `[d]`. -/
theorem staged_maximal :
    Execution.ListsClasses (S all .maximal) all .maximal (fun _ => True)
      [single (.inr κMax), single (.inl .eb), single (.inl .d)] where
  accepted ε hε := by
    have hε' : ∃ s, ε = single s := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hε
      rcases hε with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨s, rfl⟩ := hε'
    refine single_accepted fun k x hx hreq => ?_
    obtain ⟨-, i, k', y, hy, hxy⟩ := hreq
    exact staged_not_complementary first_maximal hx hy hxy
  resolvent _ _ := trivial
  pairwise := by
    refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, List.pairwise_singleton _ _⟩⟩
    · intro δ hδ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl <;> rw [isomorphic_single_iff] <;> exact nofun
    · intro δ hδ
      rw [List.mem_singleton] at hδ
      subst hδ
      rw [isomorphic_single_iff]
      exact nofun
  complete ε hε _ := by
    obtain ⟨s, rfl⟩ := staged_eq_single first_maximal hε.admissible
    rcases s with j | κ
    · cases j
      · exact ⟨_, by simp, Isomorphic.refl _⟩
      · exact ⟨_, by simp, Isomorphic.refl _⟩
    · have hκ : κ = κMax := by
        obtain ⟨δ', hδ', hiso⟩ := first_maximal.complete _ (Execution.rep_accepted _ _ _ κ) trivial
        rw [List.mem_singleton] at hδ'
        subst hδ'
        exact Execution.eq_mk_of_isomorphic _ hiso
      subst hκ
      exact ⟨_, by simp, Isomorphic.refl _⟩

theorem resolvent_staged_piece :
    (single (.inr κMax) : Interaction (Rest ⊕ Execution Ψ all .maximal)).resolvent
      (S all .maximal) = [.literal plusEa] := by
  rw [resolvent_single_of_ground] <;> rw [staged_piece first_maximal]
  intro x hx ρ
  rw [List.mem_singleton] at hx
  subst hx
  rfl

theorem resolvent_staged_eb {A : Sym → Prop} {c : Completion} :
    (single (.inl .eb) : Interaction (Rest ⊕ Execution Ψ A c)).resolvent (S A c) =
      [.literal minusEb] :=
  resolvent_single_of_ground fun x hx ρ => by
    simp only [S, staged, Sum.elim_inl, Ψ', List.mem_singleton] at hx
    subst hx
    rfl

theorem resolvent_staged_d {A : Sym → Prop} {c : Completion} :
    (single (.inl .d) : Interaction (Rest ⊕ Execution Ψ A c)).resolvent (S A c) =
      [.term (.symbol .d)] :=
  resolvent_single_of_ground fun x hx ρ => by
    simp only [S, staged, Sum.elim_inl, Ψ', List.mem_singleton] at hx
    subst hx
    rfl

/-- **Closure on `{c, e}`: the staged programme has exactly one class**, the single instance of
`[d]`: closure requires `+e(a)` and `−e(b)`, and they cannot be linked. -/
theorem staged_closed :
    Execution.ListsClasses (S onlyC .closed) cAndE .closed (fun _ => True)
      [single (.inl .d)] where
  accepted ε hε := by
    rw [List.mem_singleton] at hε
    subst hε
    refine single_accepted fun k x hx => ?_
    rcases k with _ | k <;> simp [S, staged, Ψ'] at hx
  resolvent _ _ := trivial
  pairwise := List.pairwise_singleton _ _
  complete ε hε _ := by
    obtain ⟨s, rfl⟩ := staged_eq_single first_closed hε.admissible
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rcases s with j | κ
    · cases j
      · exact absurd (hε.complete ⟨0, 0⟩ minusEb rfl (Or.inr rfl)) (by simp [single, endpoints])
      · exact Isomorphic.refl _
    · have hx : (single (.inr κ) : Interaction (Rest ⊕ Execution Ψ onlyC .closed)).literal
          (S onlyC .closed) ⟨0, 0⟩ = some plusEa := by
        simp [literal, item, single, staged_piece first_closed κ]
      exact absurd (hε.complete ⟨0, 0⟩ plusEa hx (Or.inr rfl)) (by simp [single, endpoints])

end Eligibility

end Examples

end TranscendentalSyntax
