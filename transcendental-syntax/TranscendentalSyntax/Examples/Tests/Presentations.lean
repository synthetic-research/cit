import TranscendentalSyntax.Examples.Tools.Classes
import TranscendentalSyntax.Interactions.VariableArguments
import TranscendentalSyntax.Sources.Tests.Orthogonality

/-!
# Two presentations of one programme

The programmes

  `Ψa = [a(X), +d(X)] + [+e(X), f(X)]` and `Ψb = [a(X), +d(X)] + [+e(Y), f(Y)]`

differ only in the name of the variable of their second clause. Here `a`, `d`, `e` and `f` are
symbols, `a(t)` and `f(t)` are terms, `±d(t)` and `±e(t)` are literals, and `X` and `Y` are the
variables `0` and `1`. Both belong to one family `Ψ y`, whose second clause has the variable `y`
(`Ψa = Ψ 0`, `Ψb = Ψ 1`). Each is tested against

  `T = [−d(X), −e(X)]`,

with every symbol selected (`a` and `f` head no literal) and structural maximality
(`Completion.maximal`). For every `y`:

* **The presentations are clause by clause variants** (`variant_Ψ`; for `Ψa` and `Ψb`,
  `variant_presentations`): each clause of one is a variant of the clause of the other at the same
  index.
* **The union `Ψ y + T` has exactly one class** (`oneClass`): the path `[a(X), +d(X)]` —
  `[−d(X), −e(X)]` — `[+e(Y), f(Y)]`, whose test clause has its `−d(X)` linked to the `+d(X)` and
  its `−e(X)` to the `+e(Y)` (`path`, `path_accepted`). Every literal of the union has a
  complementary literal (`hasPartner`), so an accepted interaction links all its literals; the only
  links are between `±d` and between `±e` (`linked_cases`), which forces the path
  (`isomorphic_path`).
* **Its resolvent is a variant of `[a(X), f(X)]`** (`variant_resolvent_path`): the links set the
  variables of the three clauses equal, so the two terms left share one variable
  (`resolvent_path`).
* **⊥1 holds**, on counts and on sets (`orthogonal_oneClass`, `orthogonal_oneResolvent`).
* **An invariant of variants.** A clause that is, up to order, `a(t)` and `f(t)` for one term `t`
  (`SharedArgument`) has only such instances (`SharedArgument.of_instanceOf`), hence only such
  variants (`SharedArgument.of_variant`). The resolvent of the path is one
  (`sharedArgument_resolvent_path`); a clause with `a(t₁)` and `f(t₂)` for different `t₁` and `t₂`
  is not (`not_sharedArgument_of_mem`).

`Audit/RootsPresentation.lean` reads ES2022's ⊥R on these programmes: with the roots as printed,
`Ψa ⊥R T` holds and `Ψb ⊥R T` fails; with the roots renamed apart, both fail.

The clauses are written in the order of the old library: no item is reordered. No source statement
is proved here. The example is the old library's `Calibration/RootsOrthogonalityExamples.lean`, at
the archive tag `pre-reconstruction`, there in ES2022's words with only `d` and `e` selected.
-/

namespace TranscendentalSyntax

namespace Examples

namespace Presentations

open Interaction

/-! ## The programmes -/

/-- The symbols: `a` and `f` head terms, `d` and `e` head literals. -/
inductive Sym where
  | a
  | d
  | e
  | f
  deriving DecidableEq, Repr

/-- The clauses of a presentation. -/
inductive Idx where
  /-- `[a(X), +d(X)]` -/
  | p
  /-- `[+e(Y), f(Y)]` -/
  | q
  deriving DecidableEq, Repr

/-- The term `s(t)`. -/
def app (s : Sym) (t : Term Sym) : Term Sym :=
  .pair (.symbol s) t

/-- `+d(X)` -/
def plusD : Literal Sym := ⟨.pos, .d, .var 0⟩

/-- `+e(Y)`, where `Y` is the variable `y`. -/
def plusE (y : Nat) : Literal Sym := ⟨.pos, .e, .var y⟩

/-- `−d(X)` -/
def minusD : Literal Sym := ⟨.neg, .d, .var 0⟩

/-- `−e(X)` -/
def minusE : Literal Sym := ⟨.neg, .e, .var 0⟩

/-- The presentation `[a(X), +d(X)] + [+e(Y), f(Y)]`, where `Y` is the variable `y`. -/
def Ψ (y : Nat) : Idx → Clause Sym
  | .p => [.term (app .a (.var 0)), .literal plusD]
  | .q => [.literal (plusE y), .term (app .f (.var y))]

/-- `Ψa = [a(X), +d(X)] + [+e(X), f(X)]`. -/
abbrev Ψa : Idx → Clause Sym :=
  Ψ 0

/-- `Ψb = [a(X), +d(X)] + [+e(Y), f(Y)]`. -/
abbrev Ψb : Idx → Clause Sym :=
  Ψ 1

/-- The test `T = [−d(X), −e(X)]`. -/
def T : Unit → Clause Sym :=
  fun _ => [.literal minusD, .literal minusE]

/-- Every symbol is selected. -/
def all : Sym → Prop :=
  fun _ => True

/-- The union of a presentation and the test. -/
abbrev U (y : Nat) : Idx ⊕ Unit → Clause Sym :=
  Sum.elim (Ψ y) T

/-- The clause `[a(t), f(t)]`. -/
def af (t : Term Sym) : Clause Sym :=
  [.term (app .a t), .term (app .f t)]

/-! ## The presentations are variants -/

/-- `[a(X), f(X)]` and `[a(Y), f(Y)]` are variants, for any two variables. -/
theorem variant_af (u v : Nat) : Clause.Variant (af (.var u)) (af (.var v)) :=
  ⟨⟨fun _ => .var v, .refl _⟩, ⟨fun _ => .var u, .refl _⟩⟩

/-- **The presentations are clause by clause variants.** -/
theorem variant_Ψ (y y' : Nat) (i : Idx) : Clause.Variant (Ψ y i) (Ψ y' i) := by
  cases i with
  | p => exact Clause.Variant.refl _
  | q => exact ⟨⟨fun _ => .var y', .refl _⟩, ⟨fun _ => .var y, .refl _⟩⟩

/-- **`Ψa` and `Ψb` are clause by clause variants**: each clause of one is a variant of the clause
of the other at the same index. -/
theorem variant_presentations (i : Idx) : Clause.Variant (Ψa i) (Ψb i) :=
  variant_Ψ 0 1 i

/-! ## Literals and partners -/

/-- **The literals of the union.** -/
theorem literal_U {y : Nat} {δ : Interaction (Idx ⊕ Unit)} {o : Occurrence} {x : Literal Sym}
    (h : δ.literal (U y) o = some x) :
    (δ.instances[o.inst]? = some (.inl .p) ∧ o.pos = 1 ∧ x = plusD) ∨
      (δ.instances[o.inst]? = some (.inl .q) ∧ o.pos = 0 ∧ x = plusE y) ∨
      (δ.instances[o.inst]? = some (.inr ()) ∧ o.pos = 0 ∧ x = minusD) ∨
      (δ.instances[o.inst]? = some (.inr ()) ∧ o.pos = 1 ∧ x = minusE) := by
  obtain ⟨i, hi, hk⟩ := item_eq_some.1 (literal_eq_some.1 h)
  rcases o with ⟨n, k⟩
  rcases i with i | ⟨⟩
  · cases i <;> rcases k with _ | _ | k <;> simp [U, Ψ] at hk
    · exact Or.inl ⟨hi, rfl, hk.symm⟩
    · exact Or.inr (Or.inl ⟨hi, rfl, hk.symm⟩)
  · rcases k with _ | _ | k <;> simp [U, T] at hk
    · exact Or.inr (Or.inr (Or.inl ⟨hi, rfl, hk.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hi, rfl, hk.symm⟩))

/-- The arguments of the literals of the union are variables. -/
theorem varArgs (y : Nat) : VarArgs (U y) := by
  intro i k a hk
  rcases i with i | ⟨⟩
  · cases i <;> rcases k with _ | _ | k <;> simp [U, Ψ] at hk <;> subst hk
    · exact ⟨0, rfl⟩
    · exact ⟨y, rfl⟩
  · rcases k with _ | _ | k <;> simp [U, T] at hk <;> subst hk
    · exact ⟨0, rfl⟩
    · exact ⟨0, rfl⟩

theorem complementary_plusD_minusD : plusD.Complementary minusD :=
  Literal.complementary_of_vars (fun h => nomatch h) rfl ⟨0, rfl⟩ ⟨0, rfl⟩

theorem complementary_plusE_minusE (y : Nat) : (plusE y).Complementary minusE :=
  Literal.complementary_of_vars (fun h => nomatch h) rfl ⟨y, rfl⟩ ⟨0, rfl⟩

/-- **Every literal of the union has a complementary literal.** -/
theorem hasPartner {y : Nat} {i : Idx ⊕ Unit} {k : Nat} {a : Literal Sym}
    (hk : (U y i)[k]? = some (.literal a)) : HasPartner (U y) a := by
  rcases i with i | ⟨⟩
  · cases i <;> rcases k with _ | _ | k <;> simp [U, Ψ] at hk <;> subst hk
    · exact ⟨.inr (), 0, minusD, rfl, complementary_plusD_minusD⟩
    · exact ⟨.inr (), 1, minusE, rfl, complementary_plusE_minusE y⟩
  · rcases k with _ | _ | k <;> simp [U, T] at hk <;> subst hk
    · exact ⟨.inl .p, 1, plusD, rfl, complementary_plusD_minusD.symm⟩
    · exact ⟨.inl .q, 0, plusE y, rfl, (complementary_plusE_minusE y).symm⟩

/-- In an accepted interaction over the union, every literal is linked. -/
theorem mem_endpoints_of_literal {y : Nat} {δ : Interaction (Idx ⊕ Unit)}
    (hδ : δ.Accepted (U y) all .maximal) {o : Occurrence} {a : Literal Sym}
    (ha : δ.literal (U y) o = some a) : o ∈ δ.endpoints := by
  obtain ⟨i, -, hk⟩ := item_eq_some.1 (literal_eq_some.1 ha)
  exact hδ.complete o a ha ⟨trivial, hasPartner hk⟩

/-- **The links of the union**: between the `+d(X)` of `[a(X), +d(X)]` and the `−d(X)` of the test,
or between the `+e(Y)` of `[+e(Y), f(Y)]` and the `−e(X)` of the test, in either order. -/
theorem linked_cases {y : Nat} {δ : Interaction (Idx ⊕ Unit)} (hadm : δ.Admissible (U y) all)
    {o o' : Occurrence} (h : δ.Linked o o') :
    (δ.instances[o.inst]? = some (.inl .p) ∧ o.pos = 1 ∧
        δ.instances[o'.inst]? = some (.inr ()) ∧ o'.pos = 0) ∨
      (δ.instances[o.inst]? = some (.inl .q) ∧ o.pos = 0 ∧
        δ.instances[o'.inst]? = some (.inr ()) ∧ o'.pos = 1) ∨
      (δ.instances[o.inst]? = some (.inr ()) ∧ o.pos = 0 ∧
        δ.instances[o'.inst]? = some (.inl .p) ∧ o'.pos = 1) ∨
      (δ.instances[o.inst]? = some (.inr ()) ∧ o.pos = 1 ∧
        δ.instances[o'.inst]? = some (.inl .q) ∧ o'.pos = 0) := by
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, δ.literal (U y) o = some a ∧ δ.literal (U y) o' = some b ∧
      a.Complementary b := by
    rcases h with h | h
    · obtain ⟨a, b, ha, hb, -, hab⟩ := hadm.complementary _ h
      exact ⟨a, b, ha, hb, hab⟩
    · obtain ⟨a, b, ha, hb, -, hab⟩ := hadm.complementary _ h
      exact ⟨b, a, hb, ha, hab.symm⟩
  rcases literal_U ha with ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩ <;>
    rcases literal_U hb with ⟨h₃, h₄, rfl⟩ | ⟨h₃, h₄, rfl⟩ | ⟨h₃, h₄, rfl⟩ | ⟨h₃, h₄, rfl⟩
  all_goals first
    | exact Or.inl ⟨h₁, h₂, h₃, h₄⟩
    | exact Or.inr (Or.inl ⟨h₁, h₂, h₃, h₄⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨h₁, h₂, h₃, h₄⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨h₁, h₂, h₃, h₄⟩))
    | (exfalso; simp [Literal.Complementary, plusD, plusE, minusD, minusE] at hab)

/-! ## The class -/

/-- **The path**: the test clause (instance `0`), its `−d(X)` linked to the `+d(X)` of
`[a(X), +d(X)]` (instance `1`) and its `−e(X)` to the `+e(Y)` of `[+e(Y), f(Y)]` (instance `2`). -/
def path : Interaction (Idx ⊕ Unit) :=
  ⟨[.inr (), .inl .p, .inl .q], [(⟨0, 0⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨2, 0⟩)]⟩

theorem path_admissible (y : Nat) : path.Admissible (U y) all where
  nonempty := by simp [path]
  complementary := by
    intro l hl
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨minusD, plusD, rfl, rfl, trivial, complementary_plusD_minusD.symm⟩
    · exact ⟨minusE, plusE y, rfl, rfl, trivial, (complementary_plusE_minusE y).symm⟩
  disjoint := by
    show (([(⟨0, 0⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨2, 0⟩)] : List Link).flatMap fun l => [l.1, l.2]).Nodup
    decide
  connected := by
    intro n hn
    simp only [path, List.length_cons, List.length_nil] at hn
    match n, hn with
    | 0, _ => exact .refl 0
    | 1, _ => exact .single ⟨(⟨0, 0⟩, ⟨1, 1⟩), by simp [path], Or.inl ⟨rfl, rfl⟩⟩
    | 2, _ => exact .single ⟨(⟨0, 1⟩, ⟨2, 0⟩), by simp [path], Or.inl ⟨rfl, rfl⟩⟩

/-- The occurrences of the path that hold literals are linked. -/
theorem path_accepted (y : Nat) : path.Accepted (U y) all .maximal where
  admissible := path_admissible y
  solvable := solvable_of_varArgs (varArgs y) path
  complete := complete_of_linked fun o a ha => by
    rcases literal_U ha with ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩ <;>
      rcases o with ⟨n, k⟩ <;> simp only at h₂ <;> subst h₂ <;>
      rcases n with _ | _ | _ | n <;> simp [path] at h₁ <;> decide

/-- **Every accepted interaction over the union is the path.** -/
theorem isomorphic_path {y : Nat} {δ : Interaction (Idx ⊕ Unit)}
    (hδ : δ.Accepted (U y) all .maximal) : path.Isomorphic δ := by
  have hadm := hδ.admissible
  have hlit : ∀ {o : Occurrence} {a : Literal Sym}, δ.literal (U y) o = some a →
      o ∈ δ.endpoints := fun ha => mem_endpoints_of_literal hδ ha
  -- An instance of the test.
  obtain ⟨mT, hmT⟩ : ∃ m, δ.instances[m]? = some (Sum.inr () : Idx ⊕ Unit) := by
    obtain ⟨s, hs⟩ : ∃ s, δ.instances[0]? = some s := by
      cases h : δ.instances with
      | nil => exact absurd h hadm.nonempty
      | cons s _ => exact ⟨s, rfl⟩
    rcases s with (_ | _) | ⟨⟩
    · obtain ⟨o', ho'⟩ := exists_linked_of_mem_endpoints
        (hlit (o := ⟨0, 1⟩) (a := plusD) (by simp [literal, item, hs, U, Ψ]))
      rcases linked_cases hadm ho' with ⟨-, -, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨_, h⟩
      all_goals simp [hs] at h
    · obtain ⟨o', ho'⟩ := exists_linked_of_mem_endpoints
        (hlit (o := ⟨0, 0⟩) (a := plusE y) (by simp [literal, item, hs, U, Ψ]))
      rcases linked_cases hadm ho' with ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · simp [hs] at h
      · exact ⟨_, h⟩
      all_goals simp [hs] at h
    · exact ⟨0, hs⟩
  -- Its two literals are linked to the `+d(X)` of an instance of `[a(X), +d(X)]` and to the
  -- `+e(Y)` of an instance of `[+e(Y), f(Y)]`.
  obtain ⟨⟨mp, kp⟩, hlp⟩ := exists_linked_of_mem_endpoints
    (hlit (o := ⟨mT, 0⟩) (a := minusD) (by simp [literal, item, hmT, U, T]))
  obtain ⟨⟨mq, kq⟩, hlq⟩ := exists_linked_of_mem_endpoints
    (hlit (o := ⟨mT, 1⟩) (a := minusE) (by simp [literal, item, hmT, U, T]))
  obtain ⟨hmp, rfl⟩ : δ.instances[mp]? = some (Sum.inl Idx.p : Idx ⊕ Unit) ∧ kp = 1 := by
    rcases linked_cases hadm hlp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, h'⟩ | ⟨-, h, -⟩ <;>
      simp_all
  obtain ⟨hmq, rfl⟩ : δ.instances[mq]? = some (Sum.inl Idx.q : Idx ⊕ Unit) ∧ kq = 0 := by
    rcases linked_cases hadm hlq with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h, h'⟩ <;>
      simp_all
  have hTp : mT ≠ mp := fun h => by simp_all
  have hTq : mT ≠ mq := fun h => by simp_all
  have hpq : mp ≠ mq := fun h => by simp_all
  refine isomorphic_of_local [mT, mp, mq] rfl (by simp [hTp, hTq, hpq]) (by simp) ?_ ?_ ?_ ?_
    (fun l hl => (hadm.inst_lt_of_mem_links hl).1) hadm.disjoint hadm.connected
  · intro i hi
    match i, hi with
    | 0, _ => simpa [path] using hmT
    | 1, _ => simpa [path] using hmp
    | 2, _ => simpa [path] using hmq
  · intro l hl
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp
  · intro l hl
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simpa [Occurrence.relabel] using hlp
    · simpa [Occurrence.relabel] using hlq
  · intro o o' h ho
    rcases o with ⟨n, k⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases linked_cases hadm h with ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩ <;>
      simp only at h₁ h₂ <;> subst h₂ <;>
      rcases ho with rfl | rfl | rfl <;> simp_all [path, Occurrence.relabel]

/-- **The union has exactly one class**, the path. -/
theorem oneClass (y : Nat) : Execution.OneClass (U y) all .maximal :=
  ⟨path, path_accepted y, fun _ h => isomorphic_path h⟩

/-! ## The resolvent -/

theorem equations_path (y : Nat) :
    path.equations (U y) =
      [(.var (slot 0 0), .var (slot 1 0)), (.var (slot 0 0), .var (slot 2 y))] :=
  rfl

theorem unlinked_path (y : Nat) : path.unlinked (U y) = [⟨1, 0⟩, ⟨2, 1⟩] := by
  rfl

/-- **The resolvent of the path** is `[a(Z), f(Z)]` for a variable `Z`: the links set the variables
of the three clauses equal. -/
theorem resolvent_path (y : Nat) : ∃ u, path.resolvent (U y) = af (.var u) := by
  obtain ⟨μ, hμ, hvar⟩ := unifier_var_of_varArgs (varArgs y) path
  have hs := (unifier_principal hμ).1
  rw [equations_path] at hs
  have e₁ : μ (slot 0 0) = μ (slot 1 0) := by
    simpa using hs _ (List.mem_cons_self)
  have e₂ : μ (slot 0 0) = μ (slot 2 y) := by
    simpa using hs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨u, hu⟩ := hvar (slot 0 0)
  refine ⟨u, ?_⟩
  rw [resolvent, hμ, Option.getD_some, resolventWith, unlinked_path]
  simp [item, path, U, Ψ, af, app, Item.rename, Item.subst, ← e₁, ← e₂, hu]

/-- **The resolvent of the path is a variant of `[a(X), f(X)]`.** -/
theorem variant_resolvent_path (y : Nat) : Clause.Variant (path.resolvent (U y)) (af (.var 0)) := by
  obtain ⟨u, hu⟩ := resolvent_path y
  rw [hu]
  exact variant_af u 0

/-! ## ⊥1 -/

/-- **⊥1 holds on counts**: `Ψ y + T` has exactly one class. -/
theorem orthogonal_oneClass (y : Nat) : Orthogonal.OneClass (Ψ y) T all .maximal :=
  oneClass y

/-- **⊥1 holds on sets.** -/
theorem orthogonal_oneResolvent (y : Nat) : Orthogonal.OneResolvent (Ψ y) T all .maximal :=
  (oneClass y).oneResolvent

/-! ## An invariant of variants -/

/-- The clause is, up to order, `a(t)` and `f(t)` for one term `t`: its two terms share their
argument. -/
def SharedArgument (r : Clause Sym) : Prop :=
  ∃ t, r.Perm (af t)

/-- An instance of such a clause is one. -/
theorem SharedArgument.of_instanceOf {r r' : Clause Sym} (h : SharedArgument r)
    (hi : Clause.InstanceOf r r') : SharedArgument r' := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨ρ, hρ⟩ := hi
  exact ⟨t.subst ρ, hρ.symm.trans (ht.map (Item.subst ρ))⟩

/-- A variant of such a clause is one. -/
theorem SharedArgument.of_variant {r r' : Clause Sym} (h : SharedArgument r)
    (hv : Clause.Variant r r') : SharedArgument r' :=
  h.of_instanceOf hv.1

/-- A clause with `a(t₁)` and `f(t₂)`, for different `t₁` and `t₂`, is not one. -/
theorem not_sharedArgument_of_mem {r : Clause Sym} {t₁ t₂ : Term Sym}
    (h₁ : .term (app .a t₁) ∈ r) (h₂ : .term (app .f t₂) ∈ r) (hne : t₁ ≠ t₂) :
    ¬ SharedArgument r := by
  rintro ⟨t, ht⟩
  have m₁ := ht.subset h₁
  have m₂ := ht.subset h₂
  simp [af, app] at m₁ m₂
  exact hne (m₁.trans m₂.symm)

/-- The resolvent of the path is one. -/
theorem sharedArgument_resolvent_path (y : Nat) : SharedArgument (path.resolvent (U y)) := by
  obtain ⟨u, hu⟩ := resolvent_path y
  exact ⟨.var u, by rw [hu]⟩

end Presentations

end Examples

end TranscendentalSyntax
