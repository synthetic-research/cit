import TranscendentalSyntax.Staging.RenamingStages
import TranscendentalSyntax.Examples.Tools.Listing

/-!
# (Lc) without semantic separation

The converse counterexample of the paper's Remark 4.19. In the programme

  `Φ = [+b(X), +a(X)] + [−b(0)] + [−a(0)]`,

execute the symbol `b` first and then `a`.

* The pair `δ₀` linking `+b(X)` to `−b(0)` is accepted on `{b}` under structural maximality
  (`accepted_pair`), and the item of its resolvent in the place of `+a(X)` is `+a(0)`
  (`getElem?_resolvent_pair`). The clause `[−a(0)]` alone is accepted too
  (`accepted_single`), with resolvent `[−a(0)]` (`getElem?_resolvent_single`).
* (Lc) holds (`keepsPartnersInResolvents`). An unlinked `−a(0)` stays `−a(0)`, complementary to
  the `+a(0)` of the class of `δ₀`. An unlinked `+a(X)` lies next to a `+b(X)`, which structural
  maximality links to `−b(0)` (`partner_plusB`); the link sets `X` to `0`, so the item in its
  place is `+a(0)`, complementary to the `−a(0)` of the class of `[−a(0)]`.
* Semantic separation fails (`not_onlyRenames`): in `δ₀`, executing `b` turns the unlinked
  `+a(X)` into `+a(0)`, which renames no variable.
* So executing `b` and then `a` gives the same resolvents as executing `{a, b}` at once, by
  Proposition 4.18 (`sameResolvents_twoStages_example`), while the old library's theorem does not
  apply.

Sources. The paper's Remark 4.19 (`rem:library-confluence`): "The converse fails:
`Φ = [+b(X), +a(X)] ⊎ [−b(0)] ⊎ [−a(0)]`, with `A = {b}` executed first and `B = {a}`, satisfies
(Lc), since the `A`-class `[+b(X), +a(X)] ⋈_b [−b(0)]` exposes `+a(0)` and the single star `[−a(0)]`
exposes `−a(0)`, but executing `A` instantiates the free ray `+a(X)` to `+a(0)`, so semantic
separation fails." Semantic separation is the old library's `RawConstellation.RenamesSelected`,
`OnlyRenames` in `Staging/RenamingStages.lean`.
-/

namespace TranscendentalSyntax

namespace Examples

namespace OnlyRenames

open Interaction FiniteUnification Staging

/-- The symbols of the example: `a` and `b` head literals, and `zero` is a constant. -/
inductive Sym where
  | a
  | b
  | zero
  deriving DecidableEq, Repr

/-- The clauses of the programme. -/
inductive Idx where
  /-- `[+b(X), +a(X)]` -/
  | ba
  /-- `[−b(0)]` -/
  | b
  /-- `[−a(0)]` -/
  | a
  deriving DecidableEq, Repr

/-- The literal `+b(X)`. -/
def plusB : Literal Sym := ⟨.pos, .b, .var 0⟩

/-- The literal `+a(X)`. -/
def plusA : Literal Sym := ⟨.pos, .a, .var 0⟩

/-- The literal `−b(0)`. -/
def minusB : Literal Sym := ⟨.neg, .b, .symbol .zero⟩

/-- The literal `−a(0)`. -/
def minusA : Literal Sym := ⟨.neg, .a, .symbol .zero⟩

/-- The literal `+a(0)`. -/
def plusA₀ : Literal Sym := ⟨.pos, .a, .symbol .zero⟩

/-- The programme `Φ = [+b(X), +a(X)] + [−b(0)] + [−a(0)]`. -/
def Φ : Idx → Clause Sym
  | .ba => [.literal plusB, .literal plusA]
  | .b => [.literal minusB]
  | .a => [.literal minusA]

/-- The first-stage symbols `{b}`. -/
abbrev first : Sym → Prop := (· = .b)

/-- The second-stage symbols `{a}`. -/
abbrev second : Sym → Prop := (· = .a)

theorem plusB_complementary_minusB : plusB.Complementary minusB :=
  ⟨(fun h => nomatch h), rfl, fun _ => .symbol .zero, Term.var, rfl⟩

theorem plusA₀_complementary_minusA : plusA₀.Complementary minusA :=
  ⟨(fun h => nomatch h), rfl, Term.var, Term.var, rfl⟩

/-- The only literal of the programme complementary to `+b(X)` is `−b(0)`. -/
theorem partner_plusB {j : Idx} {k : Nat} {y : Literal Sym}
    (h : (Φ j)[k]? = some (.literal y)) (hc : plusB.Complementary y) : y = minusB := by
  obtain ⟨hs, hf, -⟩ := hc
  cases j with
  | ba =>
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
  | b =>
      match k, h with
      | 0, h =>
          simp only [Φ, List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq] at h
          subst h
          rfl
      | _ + 1, h => simp [Φ] at h
  | a =>
      match k, h with
      | 0, h =>
          simp only [Φ, List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq] at h
          subst h
          exact absurd hf (by decide)
      | _ + 1, h => simp [Φ] at h

/-! ### The two classes that expose literals of `a` -/

/-- The pair linking `+b(X)` to `−b(0)`. -/
def δ₀ : Interaction Idx :=
  pair .ba .b 0 0

/-- The clause `[−a(0)]` alone. -/
def δ₁ : Interaction Idx :=
  single .a

theorem accepted_pair : δ₀.Accepted Φ first .maximal := by
  refine ⟨pair_admissible (a := plusB) (b := minusB) rfl rfl rfl plusB_complementary_minusB,
    pair_solvable (a := plusB) (b := minusB) rfl rfl (fun _ => .symbol .zero) rfl,
    pair_complete (fun k₀ x hx hreq => ?_) (fun k₀ x hx _ => ?_)⟩
  · match k₀, hx with
    | 0, _ => rfl
    | 1, hx =>
        simp only [Φ, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Item.literal.injEq] at hx
        subst hx
        exact absurd hreq.1 (by decide)
    | _ + 2, hx => simp [Φ] at hx
  · match k₀, hx with
    | 0, _ => rfl
    | _ + 1, hx => simp [Φ] at hx

theorem accepted_single : δ₁.Accepted Φ first .maximal := by
  refine single_accepted fun k x hx hreq => ?_
  match k, hx with
  | 0, hx =>
      simp only [Φ, List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq] at hx
      subst hx
      exact absurd hreq.1 (by decide)
  | _ + 1, hx => simp [Φ] at hx

/-- The substitution of a resolvent solves the equations of a solvable interaction. -/
theorem solves_unifier {δ : Interaction Idx} (h : δ.Solvable Φ) :
    Solves (δ.equations Φ) ((δ.unifier Φ).getD .var) := by
  obtain ⟨μ, hμ⟩ := solvable_iff_unifier.1 h
  rw [hμ]
  exact (unifier_principal hμ).1

/-- In the resolvent of `δ₀`, the place of `+a(X)` holds `+a(0)`. -/
theorem getElem?_resolvent_pair : (δ₀.resolvent Φ)[0]? = some (.literal plusA₀) := by
  have hres := getElem?_resolvent_of_literal (δ := δ₀) (P := Φ) (p := 0) (u := ⟨0, 1⟩)
    (r := plusA) (by decide) rfl
  have heq : δ₀.equations Φ = [(plusB.arg.rename (slot 0), minusB.arg.rename (slot 1))] :=
    pair_equations rfl rfl
  have hmem : (plusB.arg.rename (slot 0), minusB.arg.rename (slot 1)) ∈ δ₀.equations Φ := by
    rw [heq]
    exact List.mem_singleton.2 rfl
  have hμ := solves_unifier accepted_pair.solvable _ hmem
  rw [hres]
  simp only [Term.rename, plusB, minusB, Term.subst] at hμ
  simp only [plusA, plusA₀, Literal.subst, Term.subst, hμ]

/-- The resolvent of `[−a(0)]` alone is `[−a(0)]`. -/
theorem getElem?_resolvent_single : (δ₁.resolvent Φ)[0]? = some (.literal minusA) :=
  getElem?_resolvent_of_literal (δ := δ₁) (P := Φ) (p := 0) (u := ⟨0, 0⟩) (r := minusA)
    (by decide) rfl

/-! ### (Lc) holds, semantic separation fails -/

/-- A linked `+b(X)` sets `X` to `0`. -/
theorem unifier_eq_zero {δ : Interaction Idx} (hδ : δ.Accepted Φ first .maximal) {n : Nat}
    (hn : δ.instances[n]? = some .ba) :
    (δ.unifier Φ).getD .var (slot n 0) = .symbol .zero := by
  have hb0 : δ.literal Φ ⟨n, 0⟩ = some plusB := literal_eq_some.2 (item_eq_some.2 ⟨.ba, hn, rfl⟩)
  have hend : (⟨n, 0⟩ : Occurrence) ∈ δ.endpoints :=
    hδ.complete ⟨n, 0⟩ plusB hb0 ⟨rfl, .b, 0, minusB, rfl, plusB_complementary_minusB⟩
  have hsolves := solves_unifier hδ.solvable
  have harg : δ.argument Φ ⟨n, 0⟩ = some (.var (slot n 0)) := by
    simp [argument, hb0, plusB, Term.rename]
  have hpartner : ∀ {o : Occurrence} {y : Literal Sym}, δ.literal Φ o = some y →
      plusB.Complementary y → δ.argument Φ o = some (.symbol .zero) := by
    intro o y hy hc
    obtain ⟨j, -, hj⟩ := item_eq_some.1 (literal_eq_some.1 hy)
    have := partner_plusB hj hc
    subst this
    simp [argument, hy, minusB, Term.rename]
  obtain ⟨⟨o₁, o₂⟩, hl, hol⟩ := mem_endpoints.1 hend
  obtain ⟨x, y, hx, hy, -, hxy⟩ := hδ.admissible.complementary _ hl
  rcases hol with h | h
  · subst h
    rw [hb0] at hx
    obtain rfl := Option.some.inj hx
    have he := hsolves _ (mem_equations_of_mem_links hl harg (hpartner hy hxy))
    simpa using he
  · subst h
    rw [hb0] at hy
    obtain rfl := Option.some.inj hy
    have he := hsolves _ (mem_equations_of_mem_links hl (hpartner hx hxy.symm) harg)
    simpa using he.symm

/-- **(Lc) holds.** -/
theorem keepsPartnersInResolvents :
    KeepsPartnersInResolvents Φ (Execution.rep Φ first .maximal) second := by
  intro κ p u r a hu hr ha hB _
  have hacc := Execution.rep_accepted Φ first .maximal κ
  have hres := getElem?_resolvent_of_literal hu hr
  rw [ha] at hres
  obtain rfl := Item.literal.inj (Option.some.inj hres)
  obtain ⟨n, k⟩ := u
  obtain ⟨i, hi, hik⟩ := item_eq_some.1 (literal_eq_some.1 hr)
  cases i with
  | ba =>
      match k, hik with
      | 0, hik =>
          simp only [Φ, List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq] at hik
          subst hik
          exact absurd hB (by decide)
      | 1, hik =>
          simp only [Φ, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Item.literal.injEq] at hik
          subst hik
          have hz := unifier_eq_zero hacc hi
          refine hasPartner_of_variant
            (F := fun κ => (Execution.rep Φ first .maximal κ).resolvent Φ)
            (k := Execution.mk Φ first .maximal δ₁ accepted_single)
            (Execution.resolvent_mk_variant accepted_single) getElem?_resolvent_single
            (σ := Term.var) (a := plusA₀) ?_ plusA₀_complementary_minusA
          simp [plusA, plusA₀, Literal.subst, hz]
      | _ + 2, hik => simp [Φ] at hik
  | b =>
      match k, hik with
      | 0, hik =>
          simp only [Φ, List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq] at hik
          subst hik
          exact absurd hB (by decide)
      | _ + 1, hik => simp [Φ] at hik
  | a =>
      match k, hik with
      | 0, hik =>
          simp only [Φ, List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq] at hik
          subst hik
          exact hasPartner_of_variant (F := fun κ => (Execution.rep Φ first .maximal κ).resolvent Φ)
            (k := Execution.mk Φ first .maximal δ₀ accepted_pair)
            (Execution.resolvent_mk_variant accepted_pair) getElem?_resolvent_pair
            (σ := Term.var) (a := minusA) rfl plusA₀_complementary_minusA.symm
      | _ + 1, hik => simp [Φ] at hik

/-- **Semantic separation fails**: executing `b` turns the unlinked `+a(X)` of `δ₀` into `+a(0)`,
which is no renaming of it. -/
theorem not_onlyRenames : ¬ Staging.OnlyRenames Φ first second := by
  intro h
  obtain ⟨f, -, hres⟩ := h δ₀ accepted_pair 0 ⟨0, 1⟩ plusA (by decide) rfl rfl (by decide)
  rw [getElem?_resolvent_pair] at hres
  have := congrArg Literal.arg (Item.literal.inj (Option.some.inj hres))
  simp [plusA₀, plusA, Literal.rename, Term.rename] at this

/-- **Proposition 4.18 applies where the old library's theorem does not**: executing `b` and then
`a` gives the same resolvents as executing `{a, b}` at once. -/
theorem sameResolvents_twoStages_example :
    Execution.SameResolvents (Execution.resolvent Φ first .maximal) second .maximal
      Φ (fun x => first x ∨ second x) .maximal :=
  sameResolvents_twoStages keepsPartnersInResolvents

end OnlyRenames

end Examples

end TranscendentalSyntax
