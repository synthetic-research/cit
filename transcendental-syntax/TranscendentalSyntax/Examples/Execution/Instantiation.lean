import TranscendentalSyntax.Execution.Maximality
import TranscendentalSyntax.Interactions.Invariance

/-!
# Structural maximality ignores solvability

The example of `docs/reconstruction.md`, §2.5. In the programme

  `Φ = [+a(X), +b(X)] + [−a(c)] + [−b(d)]`,

with `a` and `b` selected and `c ≠ d` constants, let `δ₀` be the interaction linking `+a(X)` to
`−a(c)`.

* `δ₀` is admissible (`admissible`) and solvable (`solvable`).
* No admissible solvable interaction strictly extends it (`no_solvable_strict_extension`). An
  extension must link the unlinked `+b(X)`, and its only complementary literal is `−b(d)`, but the
  link already there sets `X` to `c`.
* Yet `+b(X)` is complementary to `−b(d)`, so `δ₀` is not complete for structural maximality
  (`not_complete_maximal`), and an admissible interaction strictly extends it
  (`exists_strict_extension`, by `complete_maximal_iff`).
* It is complete for `Completion.all` and for no other completion (`complete_iff`).

So the order of structural maximality ignores solvability. On the symbols `{a}` alone, `δ₀` is
accepted for every completion (`accepted_on_a`), and its resolvent is `[+b(c)]` up to renaming
(`resolvent_variant`), which is not complementary to `−b(d)` (`not_complementary_resolvent`).
Executing `a` first, the literal `+b(…)` therefore stops being required: this is the loss the paper
calls instantiation. Staging itself is not formalised here.

Sources. The paper, after its Fact 2.10 (`fact:sat`, item F32): "Saturation is thus decided on
templates, before and independently of correctness: a diagram is not saturated as soon as a free
template is dual to some ray, even if every extension at that port is incorrect. This is the
source of the mechanism we call instantiation".
-/

namespace TranscendentalSyntax

namespace Examples

namespace Instantiation

open Interaction FiniteUnification

/-- The symbols of the example: `a` and `b` head literals, and `c` and `d` are constants. -/
inductive Sym where
  | a
  | b
  | c
  | d
  deriving DecidableEq, Repr

/-- The clauses of the programme. -/
inductive Idx where
  /-- `[+a(X), +b(X)]` -/
  | ab
  /-- `[−a(c)]` -/
  | a
  /-- `[−b(d)]` -/
  | b
  deriving DecidableEq, Repr

/-- The programme `Φ = [+a(X), +b(X)] + [−a(c)] + [−b(d)]`. -/
def Φ : Idx → Clause Sym
  | .ab => [.literal ⟨.pos, .a, .var 0⟩, .literal ⟨.pos, .b, .var 0⟩]
  | .a => [.literal ⟨.neg, .a, .symbol .c⟩]
  | .b => [.literal ⟨.neg, .b, .symbol .d⟩]

/-- The interaction linking `+a(X)` in `[+a(X), +b(X)]` to `−a(c)`. -/
def δ₀ : Interaction Idx :=
  ⟨[.ab, .a], [(⟨0, 0⟩, ⟨1, 0⟩)]⟩

/-- The literal `+b(X)`. -/
def plusB : Literal Sym := ⟨.pos, .b, .var 0⟩

/-- The literal `−b(d)`. -/
def minusB : Literal Sym := ⟨.neg, .b, .symbol .d⟩

variable {A : Sym → Prop}

theorem plusB_complementary_minusB : plusB.Complementary minusB :=
  ⟨(fun h => nomatch h), rfl, fun _ => .symbol .d, Term.var, rfl⟩

theorem admissible (ha : A .a) : δ₀.Admissible Φ A where
  nonempty := by simp [δ₀]
  complementary := by
    intro l hl
    simp only [δ₀, List.mem_singleton] at hl
    subst hl
    exact ⟨_, _, rfl, rfl, ha, (fun h => nomatch h), rfl, fun _ => .symbol .c, Term.var, rfl⟩
  disjoint := by decide
  connected := by
    intro n hn
    simp only [δ₀, List.length_cons, List.length_nil] at hn
    match n, hn with
    | 0, _ => exact .refl 0
    | 1, _ => exact .single ⟨_, List.mem_singleton.mpr rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem equations_δ₀ : δ₀.equations Φ = [(.var (slot 0 0), .symbol .c)] := rfl

theorem solvable : δ₀.Solvable Φ := by
  refine ⟨fun _ => .symbol .c, ?_⟩
  rw [equations_δ₀]
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  rfl

/-- The only unlinked occurrence of `δ₀` that holds a literal holds `+b(X)`. -/
theorem unlinked_literal {o : Occurrence} {x : Literal Sym} (hx : δ₀.literal Φ o = some x)
    (hunl : o ∉ δ₀.endpoints) : o = ⟨0, 1⟩ ∧ x = plusB := by
  obtain ⟨n, k⟩ := o
  match n, k, hx, hunl with
  | 0, 0, _, hunl => exact absurd (by decide) hunl
  | 0, 1, hx, _ =>
      refine ⟨rfl, ?_⟩
      have h : δ₀.literal Φ ⟨0, 1⟩ = some plusB := rfl
      rw [h] at hx
      exact (Option.some.inj hx).symm
  | 0, k + 2, hx, _ => simp [δ₀, literal, item, Φ] at hx
  | 1, 0, _, hunl => exact absurd (by decide) hunl
  | 1, k + 1, hx, _ => simp [δ₀, literal, item, Φ] at hx
  | n + 2, k, hx, _ => simp [δ₀, literal, item] at hx

/-- The only literal of the programme complementary to `+b(X)` is `−b(d)`. -/
theorem partner_plusB {j : Idx} {k : Nat} {y : Literal Sym}
    (h : (Φ j)[k]? = some (.literal y)) (hc : plusB.Complementary y) : y = minusB := by
  obtain ⟨hs, hf, -⟩ := hc
  cases j with
  | ab =>
      match k, h with
      | 0, h =>
          simp only [Φ, List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq] at h
          subst h
          exact absurd rfl hs
      | 1, h =>
          simp only [Φ, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Item.literal.injEq] at h
          subst h
          exact absurd rfl hs
      | _ + 2, h => simp [Φ] at h
  | a =>
      match k, h with
      | 0, h =>
          simp only [Φ, List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq] at h
          subst h
          exact absurd hf (by decide)
      | _ + 1, h => simp [Φ] at h
  | b =>
      match k, h with
      | 0, h =>
          simp only [Φ, List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq] at h
          subst h
          rfl
      | _ + 1, h => simp [Φ] at h

/-- Under a unifier, the arguments of two linked literals are equal. -/
private theorem Linked.subst_eq {ι : Type} {P : ι → Clause Sym} {δ : Interaction ι}
    {o o' : Occurrence} (hl : δ.Linked o o') {s t : Term Sym} (hs : δ.argument P o = some s)
    (ht : δ.argument P o' = some t) {ρ : Nat → Term Sym} (hρ : Solves (δ.equations P) ρ) :
    s.subst ρ = t.subst ρ := by
  rcases hl with hl | hl
  · exact hρ _ (mem_equations_of_mem_links hl hs ht)
  · exact (hρ _ (mem_equations_of_mem_links hl ht hs)).symm

/-- No admissible solvable interaction strictly extends `δ₀`. -/
theorem no_solvable_strict_extension (ha : A .a) :
    ¬ ∃ δ' : Interaction Idx, δ'.Admissible Φ A ∧ δ'.Solvable Φ ∧ δ'.StrictlyExtends δ₀ := by
  rintro ⟨δ', hadm, ⟨ρ, hρ⟩, hext⟩
  obtain ⟨f, o, ho, hunl, o', hlink⟩ := hext.exists_link (admissible ha) hadm
  obtain ⟨x, y, hx, hy, -, hxy⟩ := hadm.linked hlink
  rw [f.literal_relabel Φ ho] at hx
  obtain ⟨rfl, rfl⟩ := unlinked_literal hx hunl
  obtain ⟨j, -, hjk⟩ := item_eq_some.mp (literal_eq_some.mp hy)
  have hy' := partner_plusB hjk hxy
  subst hy'
  -- The link at `+b(X)` sets `X` to `d`.
  have hb : ρ (slot (f.toFun 0) 0) = .symbol .d := by
    have h₁ : δ'.argument Φ ((⟨0, 1⟩ : Occurrence).relabel f.toFun) =
        some (.var (slot (f.toFun 0) 0)) := by
      simp [argument, f.literal_relabel Φ ho, hx, plusB, Term.rename]
    have h₂ : δ'.argument Φ o' = some (.symbol .d) := by
      simp [argument, hy, minusB, Term.rename]
    exact Linked.subst_eq hlink h₁ h₂ hρ
  -- The link at `+a(X)` sets `X` to `c`.
  have ha' : ρ (slot (f.toFun 0) 0) = .symbol .c := by
    have hl : (⟨0, 0⟩, ⟨1, 0⟩) ∈ δ₀.links := List.mem_singleton.mpr rfl
    have hlink' := f.links_map _ hl
    have h₀ : (0 : Nat) < δ₀.instances.length := by decide
    have h₁' : (1 : Nat) < δ₀.instances.length := by decide
    have h₁ : δ'.argument Φ ((⟨0, 0⟩ : Occurrence).relabel f.toFun) =
        some (.var (slot (f.toFun 0) 0)) := by
      have : δ'.literal Φ ((⟨0, 0⟩ : Occurrence).relabel f.toFun) = some ⟨.pos, .a, .var 0⟩ :=
        (f.literal_relabel Φ h₀).trans rfl
      simp [argument, this, Term.rename]
    have h₂ : δ'.argument Φ ((⟨1, 0⟩ : Occurrence).relabel f.toFun) = some (.symbol .c) := by
      have : δ'.literal Φ ((⟨1, 0⟩ : Occurrence).relabel f.toFun) =
          some ⟨.neg, .a, .symbol .c⟩ :=
        (f.literal_relabel Φ h₁').trans rfl
      simp [argument, this, Term.rename]
    exact Linked.subst_eq hlink' h₁ h₂ hρ
  rw [ha'] at hb
  exact nomatch hb

/-- `+b(X)` is complementary to `−b(d)`, so `δ₀` is not complete for structural maximality. -/
theorem not_complete_maximal (hb : A .b) : ¬ δ₀.Complete Φ A .maximal := fun h =>
  absurd (h ⟨0, 1⟩ plusB rfl ⟨hb, .b, 0, minusB, rfl, plusB_complementary_minusB⟩) (by decide)

/-- An admissible interaction strictly extends `δ₀`. -/
theorem exists_strict_extension (ha : A .a) (hb : A .b) :
    ∃ δ' : Interaction Idx, δ'.Admissible Φ A ∧ δ'.StrictlyExtends δ₀ :=
  Classical.byContradiction fun h =>
    not_complete_maximal hb ((complete_maximal_iff (admissible ha)).mpr h)

/-- `δ₀` is complete for `Completion.all` and for no other completion. -/
theorem complete_iff (hb : A .b) (c : Completion) : δ₀.Complete Φ A c ↔ c = .all := by
  cases c with
  | all => exact ⟨fun _ => rfl, fun _ _ _ _ h => h.elim⟩
  | closed =>
      exact ⟨fun h => absurd (h ⟨0, 1⟩ plusB rfl hb) (by decide), fun h => nomatch h⟩
  | maximal => exact ⟨fun h => absurd h (not_complete_maximal hb), fun h => nomatch h⟩

/-- On the symbols `{a}` alone, `δ₀` is accepted for every completion: `+b(X)` is not
required. -/
theorem accepted_on_a (c : Completion) : δ₀.Accepted Φ (· = .a) c where
  admissible := admissible rfl
  solvable := solvable
  complete := by
    intro o x hx hreq
    by_cases hunl : o ∈ δ₀.endpoints
    · exact hunl
    · obtain ⟨-, rfl⟩ := unlinked_literal hx hunl
      have hA : plusB.symbol = Sym.a := by
        cases c with
        | all => exact hreq.elim
        | closed => exact hreq
        | maximal => exact hreq.1
      exact absurd hA (by decide)

/-- The resolvent of `δ₀` is `[+b(c)]`, up to renaming. -/
theorem resolvent_variant :
    Clause.Variant (δ₀.resolvent Φ) [.literal ⟨.pos, .b, .symbol .c⟩] := by
  have hν : Principal (δ₀.equations Φ)
      (compose (Term.single (slot 0 0) (.symbol .c)) Term.var) := by
    rw [equations_δ₀]
    have hd : Derivation [(Term.var (slot 0 0), Term.symbol Sym.c)]
        (compose (Term.single (slot 0 0) (.symbol .c)) Term.var) :=
      Derivation.eliminate (eqs := []) _ _ trivial Derivation.empty
    exact hd.principal
  obtain ⟨μ, hμ⟩ := solvable_iff_unifier.mp solvable
  have hres : δ₀.resolvent Φ = δ₀.resolventWith Φ μ := by
    simp [resolvent, hμ]
  rw [hres]
  exact (resolventWith_variant (unifier_principal hμ) hν).trans
    (Clause.Variant.of_perm (List.Perm.of_eq rfl))

/-- `+b(c)` is not complementary to `−b(d)`. -/
theorem not_complementary_resolvent :
    ¬ Literal.Complementary ⟨.pos, .b, .symbol .c⟩ minusB := by
  rintro ⟨-, -, ρ, τ, h⟩
  exact nomatch h

end Instantiation

end Examples

end TranscendentalSyntax
