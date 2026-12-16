import TranscendentalSyntax.Staging.Associativity
import TranscendentalSyntax.Execution.Trees
import TranscendentalSyntax.Interactions.Connectivity
import TranscendentalSyntax.Interactions.Renaming

/-!
# Locations

A system of locations (`Locations`) gives each symbol a pattern: a term with at most one variable
(`Term.AtMostOneVariable`). A programme is **located** on the symbols `A` (`Located`) when the
argument of each of its literals with a symbol of `A` is the pattern of its symbol, renamed by an
injective map of variables. Any renaming would do: a renaming of a term with at most one variable
is one by an injective map (`Term.AtMostOneVariable.exists_injective`, `Located.of_rename`).

**Links only rename.** Let `δ` be admissible on `A` over a programme located on `A`. Every
constant substitution solves its equations, since the two ends of a link hold literals with one
symbol, whose arguments are renamings of its pattern (`Located.solves_const`). So `δ` is solvable
(`Located.solvable`), and its principal unifier sends each variable to a variable
(`Located.unifier_var`): the constant substitution `fun _ => .var 0` factors through it. Hence the
item of its resolvent at the place of an unlinked literal `r` is `r` renamed
(`Located.getElem?_resolvent`). Consequences:

* **(Inst)** (`Staging.KeepsEachPartner`), for any pieces admissible on `A`, when the first part
  is located on `A` and on the second-stage symbols `C` (`Located.keepsEachPartner`). A literal
  whose argument has at most one variable stays complementary to its partners when renamed by any
  map (`Literal.Complementary.rename_left`). When both parts are located on `C`, (Inst) holds for
  any pieces (`Located.keepsEachPartner_direct`): every instance of a literal with a symbol of `C`
  has a common instance with each literal of the other part with the other sign and its symbol.
* **Semantic separation** (`Staging.OnlyRenames P A B`, a hypothesis of the staging results of
  `Staging/RenamingStages.lean`) when `P` is located on `A` and on `B`
  (`Located.onlyRenames`).

**Normalisation from at most one partner** (`Located.everyClauseInClass`). Let `Φ` be located on
`A`, let each of its literals with a symbol of `A` have at most one partner in it
(`Staging.AtMostOnePartner`), and let `Φ` have finitely many clauses: some list holds every index.
Then every clause of `Φ` is the clause of an instance of an interaction accepted on `A` under
structural maximality (`Staging.EveryClauseInClass`, the other hypothesis of
`Staging/RenamingStages.lean`). The interaction has as instances the clauses joined to the
given one by chains of partners (`JoinedByPartners`), each once, and links each pair of partners
among them once.

**Item F30.** A programme is **located linear** on `A` (`LocatedLinear`) when it is located on
`A`, each of its literals with a symbol of `A` has at most one partner in it, and it has finitely
many clauses. Take three programmes whose union is located linear on `A`, with every stage on `A`.
The conditions of staging (`Staging.ConditionsHold`) hold for the right bracketing
(`LocatedLinear.conditionsHold`), and for the left one, whose union is located linear too
(`LocatedLinear.bracketing`). So associativity holds on sets
(`Staging.sameResolvents_bracketings_of_locatedLinear`), and on counts when the union has finitely
many classes (`Staging.sameCounts_bracketings_of_locatedLinear`). The trefoil property and the
adjunction for such triples are in `Sources/Tests/Trefoil.lean`; `Examples/Tests/LocatedLinear.lean` gives a
triple with a variable that meets every hypothesis. A criterion for at most one partner: no symbol
occurs twice with one sign (`Staging.AtMostOnePartner.of_unique`).

Sources.
* The old library's locations (`LocatedBehaviours.lean`). Its `Locations` gives a pattern with at
  most one variable to each location, and asks the patterns of distinct locations to have no
  common instance; `Locations.At` puts a ray at a location when its colour-erased term is the
  location's pattern renamed by a permutation of variables; and `Locations.LocatedAt L S` asks each
  ray with a colour in `S` to be at a location in `L`. Its docstring reads ES2022's addresses
  (Definition 4.9) as such patterns. Here a symbol determines its pattern, so the old
  `Locations.ColourSeparated` (a colour name determines a location, `LinearLocated.lean`) holds by
  construction. The old library calls colour separation an assumption not in the sources, and
  notes by hand that ES2022's translation does not meet it as printed, since the colour `t` is at
  every address of its vehicle; a pattern for each symbol keeps that restriction. The condition on
  the patterns of distinct locations is dropped: no proof here uses it, since complementary
  literals have one symbol. A permutation is not required either: the injective map of
  `Term.AtMostOneVariable.exists_injective` exchanges two variables.
* The old library's consequences of locatedness: `Locations.LocatedAt.renamingLinked` and
  `Locations.LocatedAt.selectedAtMostOneVariable`, here `Located.getElem?_resolvent` and
  `Located.atMostOneVariable`; `Locations.LocatedAt.renamesSelected`, semantic separation, here
  `Located.onlyRenames`; and `RawConstellation.AtMostOnePartner.normalising`
  (`LinearLocated.lean`), normalisation under renaming links and support below a bound, here
  `Located.everyClauseInClass`.
* Item F30 of the paper's appendix on Lean declarations. Its hypothesis is the old library's
  `Locations.LinearPair` (`LinearLocated.lean`) for the pair `Φf ⊎ Φa` and `Φb`: a selection
  closed under `op`, colour separation, objective constellations, and for the union finite
  support, at most one partner and located rays. Here a set of symbols selects both signs of each,
  items are literals or terms, and colour separation holds by construction, so `LocatedLinear`
  keeps the last three. Its `Locations.LinearPair.executionAssoc_entries` and
  `Locations.LinearPair.executionAssoc_presentationEquivalent` (`LinearTrefoil.lean`) are
  `Staging.sameResolvents_bracketings_of_locatedLinear` and
  `Staging.sameCounts_bracketings_of_locatedLinear`, and `Locations.LinearPair.rotate` is
  `LocatedLinear.bracketing`.
* The paper's subsection on the relation to the library (`sec:library-relation`), which reports a
  sketch from one of the project's notes without checking it: "Colour separation with at most one
  partner supplies (Sep); locatedness supplies (Inst), hence (L1); with at most one partner and
  finite support, its renaming links give normalisation, hence (L2) by Proposition 4.15; and
  finitely many classes supply (Rig)." Here at most one partner gives (Sep)
  (`Staging.AtMostOnePartner.separated`), locatedness gives (Inst) (`Located.keepsEachPartner`),
  and at most one partner, locatedness and finitely many clauses give normalisation
  (`Located.everyClauseInClass`), hence (H2), and with Proposition 4.15 (item F43) (L1) and (L2)
  (`LocatedLinear.conditionsHold`). Finitely many classes give (Rig)
  (`Staging.ConditionsHold.rigid_of_finiteClasses_direct`, Proposition 4.12, item F41).
* ES2022's Theorem 5.20 (associativity), as `Staging/Associativity.lean` quotes it; its
  premise is not used.
-/

namespace TranscendentalSyntax

universe u u' u₁ u₂ u₃ w v

variable {Symbol : Type v}

/-! ### Terms with at most one variable -/

namespace Term

/-- A term has **at most one variable** when any two of its variables are equal. -/
def AtMostOneVariable (t : Term Symbol) : Prop :=
  ∀ x ∈ t.vars, ∀ y ∈ t.vars, x = y

/-- The variables of a renamed term are the images of its variables. -/
theorem mem_vars_rename {f : Nat → Nat} {t : Term Symbol} {y : Nat} :
    y ∈ (t.rename f).vars ↔ ∃ x ∈ t.vars, y = f x := by
  rw [rename, mem_vars_subst]
  simp [vars]

private theorem headD_mem {l : List Nat} {x : Nat} (hx : x ∈ l) : l.headD 0 ∈ l := by
  cases l with
  | nil => cases hx
  | cons y ys => simp

/-- The map of variables that exchanges `x` and `z`. -/
private def swap (x z y : Nat) : Nat :=
  if y = x then z else if y = z then x else y

private theorem swap_left (x z : Nat) : swap x z x = z := by
  simp [swap]

private theorem swap_injective (x z : Nat) : Function.Injective (swap x z) := by
  intro a b h
  unfold swap at h
  by_cases ha : a = x <;> by_cases hb : b = x <;> by_cases ha' : a = z <;>
    by_cases hb' : b = z <;> simp_all

namespace AtMostOneVariable

variable {t : Term Symbol}

/-- A renamed term with at most one variable has at most one variable. -/
theorem rename (h : t.AtMostOneVariable) (f : Nat → Nat) : (t.rename f).AtMostOneVariable := by
  intro x hx y hy
  obtain ⟨x', hx', rfl⟩ := mem_vars_rename.1 hx
  obtain ⟨y', hy', rfl⟩ := mem_vars_rename.1 hy
  rw [h x' hx' y' hy']

/-- A substitution acts on a term with at most one variable through its value at the first
variable of the term. -/
theorem subst_eq (h : t.AtMostOneVariable) (ρ : Nat → Term Symbol) :
    t.subst (fun _ => ρ (t.vars.headD 0)) = t.subst ρ :=
  subst_congr fun x hx => congrArg ρ (h _ (headD_mem hx) x hx)

/-- **Every renaming of a term with at most one variable is a renaming by an injective map**:
exchange the variable of the term with its image. -/
theorem exists_injective (h : t.AtMostOneVariable) (g : Nat → Nat) :
    ∃ f : Nat → Nat, Function.Injective f ∧ t.rename f = t.rename g := by
  refine ⟨swap (t.vars.headD 0) (g (t.vars.headD 0)), swap_injective _ _,
    subst_congr fun y hy => ?_⟩
  simp only [h y hy _ (headD_mem hy), swap_left]

end AtMostOneVariable

end Term

namespace Literal

/-- **A renamed literal keeps its partners when its argument has at most one variable**: a literal
complementary to `r` is complementary to `r` renamed by any map, not only an injective one. -/
theorem Complementary.rename_left {r s : Literal Symbol} (h : r.arg.AtMostOneVariable)
    (hrs : r.Complementary s) (g : Nat → Nat) : (r.rename g).Complementary s := by
  obtain ⟨hs, hf, ρ, τ, he⟩ := hrs
  refine ⟨hs, hf, fun _ => ρ (r.arg.vars.headD 0), τ, ?_⟩
  show (r.arg.rename g).subst _ = _
  rw [Term.subst_rename, ← he]
  exact h.subst_eq ρ

/-- Every renaming of a literal whose argument has at most one variable is a renaming by an
injective map. -/
theorem exists_injective_rename {r : Literal Symbol} (h : r.arg.AtMostOneVariable)
    (g : Nat → Nat) : ∃ f : Nat → Nat, Function.Injective f ∧ r.rename f = r.rename g := by
  obtain ⟨f, hf, hfg⟩ := h.exists_injective g
  exact ⟨f, hf, by unfold rename; rw [hfg]⟩

end Literal

/-! ### Locations and located programmes -/

/-- **Locations**: a pattern for each symbol, a term with at most one variable. -/
structure Locations (Symbol : Type v) where
  /-- The pattern of a symbol. -/
  pattern : Symbol → Term Symbol
  /-- Each pattern has at most one variable. -/
  atMostOneVariable : ∀ f, (pattern f).AtMostOneVariable

variable {ι : Type u} {ι' : Type u'} {L : Locations Symbol}

/-- **A programme located on `A`**: the argument of each literal with a symbol of `A` is the
pattern of its symbol, renamed by an injective map of variables. -/
def Located (L : Locations Symbol) (P : ι → Clause Symbol) (A : Symbol → Prop) : Prop :=
  ∀ i (p : Nat) a, (P i)[p]? = some (.literal a) → A a.symbol →
    ∃ f : Nat → Nat, Function.Injective f ∧ a.arg = (L.pattern a.symbol).rename f

namespace Located

open Interaction

variable {P : ι → Clause Symbol} {A B : Symbol → Prop}

/-- **Injectivity is no restriction**: a programme is located on `A` as soon as the argument of
each literal with a symbol of `A` is the pattern of its symbol renamed by some map. -/
theorem of_rename
    (h : ∀ i (p : Nat) a, (P i)[p]? = some (.literal a) → A a.symbol →
      ∃ f : Nat → Nat, a.arg = (L.pattern a.symbol).rename f) : Located L P A := by
  intro i p a ha hA
  obtain ⟨g, hg⟩ := h i p a ha hA
  obtain ⟨f, hf, hfg⟩ := (L.atMostOneVariable a.symbol).exists_injective g
  exact ⟨f, hf, hg.trans hfg.symm⟩

/-- Located on `A`, located on any smaller set of symbols. -/
theorem mono (h : Located L P A) (hBA : ∀ x, B x → A x) : Located L P B :=
  fun i p a ha hB => h i p a ha (hBA _ hB)

/-- Located programmes stay located when reindexed. -/
theorem comp {Q : ι' → Clause Symbol} (h : Located L Q A) (e : ι → ι') (hPQ : ∀ i, Q (e i) = P i) :
    Located L P A :=
  fun i p a ha hA => h (e i) p a (by rw [hPQ]; exact ha) hA

/-- The argument of a literal of a located programme with a symbol of `A` has at most one
variable. -/
theorem atMostOneVariable (h : Located L P A) {i : ι} {p : Nat} {a : Literal Symbol}
    (ha : (P i)[p]? = some (.literal a)) (hA : A a.symbol) : a.arg.AtMostOneVariable := by
  obtain ⟨f, -, hf⟩ := h i p a ha hA
  rw [hf]
  exact (L.atMostOneVariable a.symbol).rename f

/-- The same, for the literal at an occurrence of an interaction. -/
theorem literal_atMostOneVariable (h : Located L P A) {δ : Interaction ι} {o : Occurrence}
    {a : Literal Symbol} (ho : δ.literal P o = some a) (hA : A a.symbol) :
    a.arg.AtMostOneVariable :=
  let ⟨_, _, hi⟩ := item_eq_some.1 (literal_eq_some.1 ho)
  h.atMostOneVariable hi hA

/-- Under a constant substitution, the renamed argument of a literal at an occurrence, with a
symbol of `A`, is the pattern of its symbol. -/
theorem subst_const (h : Located L P A) {δ : Interaction ι} {o : Occurrence}
    {a : Literal Symbol} (ho : δ.literal P o = some a) (hA : A a.symbol) (g : Nat → Nat)
    (t : Term Symbol) :
    (a.arg.rename g).subst (fun _ => t) = (L.pattern a.symbol).subst (fun _ => t) := by
  obtain ⟨i, -, hi⟩ := item_eq_some.1 (literal_eq_some.1 ho)
  obtain ⟨f, -, hf⟩ := h i o.pos a hi hA
  rw [Term.subst_rename, hf, Term.subst_rename]

/-- **Every constant substitution solves the equations of an interaction admissible on `A`**,
over a programme located on `A`: the two ends of a link hold literals with one symbol, whose
arguments are renamings of its pattern. -/
theorem solves_const (h : Located L P A) {δ : Interaction ι} (hδ : δ.Admissible P A)
    (t : Term Symbol) : FiniteUnification.Solves (δ.equations P) (fun _ => t) := by
  intro e he
  obtain ⟨l, hl, h₁, h₂⟩ := mem_equations.1 he
  obtain ⟨a, b, ha, hb, hA, hab⟩ := hδ.complementary l hl
  obtain ⟨a', ha', he₁⟩ := argument_eq_some.1 h₁
  obtain ⟨b', hb', he₂⟩ := argument_eq_some.1 h₂
  rw [ha] at ha'
  rw [hb] at hb'
  obtain rfl := Option.some.inj ha'
  obtain rfl := Option.some.inj hb'
  rw [← he₁, ← he₂, h.subst_const ha hA, h.subst_const hb (hab.2.1 ▸ hA), hab.2.1]

/-- An interaction admissible on `A` over a programme located on `A` is solvable. -/
theorem solvable (h : Located L P A) {δ : Interaction ι} (hδ : δ.Admissible P A) :
    δ.Solvable P :=
  ⟨_, h.solves_const hδ (.var 0)⟩

variable [DecidableEq Symbol]

/-- **The unifier only renames variables**: for an interaction admissible on `A` over a programme
located on `A`, the substitution of its resolvent sends each variable to a variable. The constant
substitution `fun _ => .var 0` solves the equations (`solves_const`), so it factors through the
principal unifier, which must then send each variable to a variable. -/
theorem unifier_var (h : Located L P A) {δ : Interaction ι} (hδ : δ.Admissible P A) (x : Nat) :
    ∃ y, ((δ.unifier P).getD .var) x = .var y := by
  cases hμ : δ.unifier P with
  | none => exact ⟨x, rfl⟩
  | some μ =>
      obtain ⟨θ, hθ⟩ := (unifier_principal hμ).2 _ (h.solves_const hδ (.var 0))
      have hx := hθ x
      simp only [Option.getD_some]
      cases hμx : μ x with
      | var y => exact ⟨y, rfl⟩
      | symbol s =>
          rw [hμx] at hx
          cases hx
      | pair s t =>
          rw [hμx] at hx
          cases hx

/-- **Resolvent items are renamings**: for an interaction admissible on `A` over a programme
located on `A`, the item of the resolvent at the place of an unlinked literal `r` is `r` renamed
by a map of variables. -/
theorem getElem?_resolvent (h : Located L P A) {δ : Interaction ι} (hδ : δ.Admissible P A)
    {p : Nat} {u : Occurrence} {r : Literal Symbol} (hu : (δ.unlinked P)[p]? = some u)
    (hr : δ.literal P u = some r) :
    ∃ g : Nat → Nat, (δ.resolvent P)[p]? = some (.literal (r.rename g)) := by
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice (h.unifier_var hδ)
  refine ⟨fun y => g (slot u.inst y), ?_⟩
  have hres := Staging.getElem?_resolventWith_literal (μ := (δ.unifier P).getD .var) hu hr
  have hμ : (fun y => ((δ.unifier P).getD .var) (slot u.inst y)) =
      fun y => Term.var (g (slot u.inst y)) := funext fun y => hg _
  exact hres.trans (by rw [hμ]; rfl)

variable {K : Type w}

/-- **Locatedness gives (Inst)**, for any pieces admissible on `A`. If the first part `Ψ` is
located on `A` and on `C`, the item of a piece's resolvent at the place of an unlinked literal `r`
with a symbol of `C` is `r` renamed (`getElem?_resolvent`), and `r` has at most one variable, so
every literal complementary to `r` is complementary to that item
(`Literal.Complementary.rename_left`). -/
theorem keepsEachPartner {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
    {rep : K → Interaction ι} {C : Symbol → Prop} (hA : Located L Ψ A) (hC : Located L Ψ C)
    (hrep : ∀ k, (rep k).Admissible Ψ A) : Staging.KeepsEachPartner Ψ' Ψ rep C := by
  intro k p u r a hu hr ha hCr j q s hs hrs
  obtain ⟨g, hg⟩ := hA.getElem?_resolvent (hrep k) hu hr
  rw [hg] at ha
  obtain rfl := Item.literal.inj (Option.some.inj ha)
  exact hrs.rename_left (hC.literal_atMostOneVariable hr hCr) g

/-- **Locatedness of the union gives (Inst) for any pieces.** If both parts are located on `C`,
the item of any piece's resolvent at the place of an unlinked literal `r` with a symbol of `C` is
an instance of `r`, and a literal `s` of `Ψ'` complementary to `r` has the symbol of `r`. So the
arguments of `r` and `s` are renamings of one pattern, which has at most one variable, and every
instance of `r` has a common instance with `s`. -/
theorem keepsEachPartner_direct {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
    {rep : K → Interaction ι} {C : Symbol → Prop} (hC : Located L (Staging.direct Ψ' Ψ) C) :
    Staging.KeepsEachPartner Ψ' Ψ rep C := by
  intro k p u r a hu hr ha hCr j q s hs hrs
  have hres := Staging.getElem?_resolventWith_literal (μ := ((rep k).unifier Ψ).getD .var) hu hr
  have ha' := Item.literal.inj (Option.some.inj (ha.symm.trans hres))
  subst ha'
  obtain ⟨i, -, hi⟩ := item_eq_some.1 (literal_eq_some.1 hr)
  obtain ⟨g, -, hg⟩ := hC (.inr i) u.pos r hi hCr
  obtain ⟨g', -, hg'⟩ := hC (.inl j) q s hs (hrs.2.1 ▸ hCr)
  refine ⟨hrs.1, hrs.2.1, Term.var, fun _ => ((rep k).unifier Ψ).getD .var
    (slot u.inst (g ((L.pattern r.symbol).vars.headD 0))), ?_⟩
  show (r.arg.subst _).subst Term.var = s.arg.subst _
  rw [Term.subst_id, hg, hg', Term.subst_rename, Term.subst_rename, ← hrs.2.1]
  exact ((L.atMostOneVariable r.symbol).subst_eq _).symm

/-- **Locatedness gives semantic separation** (`Staging.OnlyRenames`): if `P` is located on `A`
and on `B`, executing `A` renames each unlinked literal with a symbol of `B` by an injective map
(`getElem?_resolvent`, `Literal.exists_injective_rename`). -/
theorem onlyRenames (hA : Located L P A) (hB : Located L P B) : Staging.OnlyRenames P A B := by
  intro δ hδ p u r hu hr hBr _
  obtain ⟨g, hg⟩ := hA.getElem?_resolvent hδ.admissible hu hr
  obtain ⟨f, hf, hfg⟩ := Literal.exists_injective_rename (hB.literal_atMostOneVariable hr hBr) g
  exact ⟨f, hf, by rw [hg, hfg]⟩

end Located

/-! ### Normalisation from at most one partner -/

section Normalisation

open Interaction

variable {Φ : ι → Clause Symbol} {A : Symbol → Prop}

/-- The literal at place `p` of clause `i` has a symbol of `A` and is complementary to the literal
at place `q` of clause `j`. -/
def PartnerAt (Φ : ι → Clause Symbol) (A : Symbol → Prop) (i : ι) (p : Nat) (j : ι) (q : Nat) :
    Prop :=
  ∃ a b, (Φ i)[p]? = some (.literal a) ∧ A a.symbol ∧ (Φ j)[q]? = some (.literal b) ∧
    a.Complementary b

namespace PartnerAt

variable {i j j' : ι} {p q q' : Nat}

/-- Partners are partners both ways: complementarity is symmetric, and complementary literals
have one symbol. -/
theorem symm (h : PartnerAt Φ A i p j q) : PartnerAt Φ A j q i p :=
  let ⟨a, b, ha, hA, hb, hab⟩ := h
  ⟨b, a, hb, hab.2.1 ▸ hA, ha, hab.symm⟩

/-- No literal is its own partner. -/
theorem irrefl : ¬ PartnerAt Φ A i p i p := by
  rintro ⟨a, b, ha, -, hb, hab⟩
  rw [ha] at hb
  obtain rfl := Item.literal.inj (Option.some.inj hb)
  exact Literal.not_complementary_self a hab

/-- With at most one partner, a literal's partner has one place. -/
theorem unique (hone : Staging.AtMostOnePartner Φ A) (h : PartnerAt Φ A i p j q)
    (h' : PartnerAt Φ A i p j' q') : j = j' ∧ q = q' := by
  obtain ⟨a, b, ha, hA, hb, hab⟩ := h
  obtain ⟨a', b', ha', -, hb', hab'⟩ := h'
  rw [ha] at ha'
  obtain rfl := Item.literal.inj (Option.some.inj ha')
  exact hone i p a j q b j' q' b' ha hA hb hb' hab hab'

end PartnerAt

/-- Clause `j` is **joined** to clause `i` when a chain of partners leads from `i` to `j`. -/
inductive JoinedByPartners (Φ : ι → Clause Symbol) (A : Symbol → Prop) (i : ι) : ι → Prop
  | refl : JoinedByPartners Φ A i i
  | tail {j k : ι} {p q : Nat} :
      JoinedByPartners Φ A i j → PartnerAt Φ A j p k q → JoinedByPartners Φ A i k

/-- With instances `cs`, the occurrences `o` and `o'` hold partners. -/
def PartnersIn (Φ : ι → Clause Symbol) (A : Symbol → Prop) (cs : List ι) (o o' : Occurrence) :
    Prop :=
  ∃ i j, cs[o.inst]? = some i ∧ cs[o'.inst]? = some j ∧ PartnerAt Φ A i o.pos j o'.pos

namespace PartnersIn

variable {cs : List ι} {o o' o'' : Occurrence}

/-- Partners are partners both ways. -/
theorem symm (h : PartnersIn Φ A cs o o') : PartnersIn Φ A cs o' o :=
  let ⟨i, j, hi, hj, h⟩ := h
  ⟨j, i, hj, hi, h.symm⟩

/-- No occurrence holds its own partner. -/
theorem ne (h : PartnersIn Φ A cs o o') : o ≠ o' := by
  rintro rfl
  obtain ⟨i, j, hi, hj, h⟩ := h
  rw [hi] at hj
  obtain rfl := Option.some.inj hj
  exact PartnerAt.irrefl h

/-- With at most one partner and instances without repetition, an occurrence's partner is
unique. -/
theorem unique (hone : Staging.AtMostOnePartner Φ A) (hnd : cs.Nodup)
    (h : PartnersIn Φ A cs o o') (h' : PartnersIn Φ A cs o o'') : o' = o'' := by
  obtain ⟨i, j, hi, hj, h⟩ := h
  obtain ⟨i', j', hi', hj', h'⟩ := h'
  rw [hi] at hi'
  obtain rfl := Option.some.inj hi'
  obtain ⟨rfl, hq⟩ := h.unique hone h'
  have hinst : o'.inst = o''.inst :=
    (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 hj).1 hnd).1 (hj.trans hj'.symm)
  cases o'
  cases o''
  simp only [Occurrence.mk.injEq]
  exact ⟨hinst, hq⟩

/-- Occurrences holding partners are occurrences of the interaction with instances `cs`. -/
theorem occurrences_mem (h : PartnersIn Φ A cs o o') :
    o ∈ (⟨cs, []⟩ : Interaction ι).occurrences Φ ∧
      o' ∈ (⟨cs, []⟩ : Interaction ι).occurrences Φ := by
  obtain ⟨i, j, hi, hj, a, b, ha, -, hb, -⟩ := h
  exact ⟨Interaction.mem_occurrences.2 ⟨i, hi, (List.getElem?_eq_some_iff.1 ha).1⟩,
    Interaction.mem_occurrences.2 ⟨j, hj, (List.getElem?_eq_some_iff.1 hb).1⟩⟩

end PartnersIn

/-- Two occurrences in one slot are equal. -/
private theorem eq_of_slot_eq {o o' : Occurrence} (h : slot o.inst o.pos = slot o'.inst o'.pos) :
    o = o' := by
  obtain ⟨h₁, h₂⟩ := slot_inj.1 h
  cases o
  cases o'
  simp only [Occurrence.mk.injEq]
  exact ⟨h₁, h₂⟩

/-- The members of a list with a property, without repetition. -/
private theorem exists_nodup_filter {α : Type _} (S : α → Prop) :
    ∀ l : List α, ∃ l' : List α, l'.Nodup ∧ ∀ x, x ∈ l' ↔ x ∈ l ∧ S x
  | [] => ⟨[], List.nodup_nil, fun x => by simp⟩
  | y :: l => by
      classical
      obtain ⟨l', hnd, hmem⟩ := exists_nodup_filter S l
      by_cases hy : S y ∧ y ∉ l'
      · refine ⟨y :: l', List.nodup_cons.2 ⟨hy.2, hnd⟩, fun x => ?_⟩
        rw [List.mem_cons, hmem, List.mem_cons]
        constructor
        · rintro (rfl | ⟨hx, hS⟩)
          · exact ⟨Or.inl rfl, hy.1⟩
          · exact ⟨Or.inr hx, hS⟩
        · rintro ⟨rfl | hx, hS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hS⟩
      · refine ⟨l', hnd, fun x => ?_⟩
        rw [hmem, List.mem_cons]
        constructor
        · rintro ⟨hx, hS⟩
          exact ⟨Or.inr hx, hS⟩
        · rintro ⟨rfl | hx, hS⟩
          · by_cases hx' : x ∈ l'
            · exact (hmem x).1 hx'
            · exact absurd ⟨hS, hx'⟩ hy
          · exact ⟨hx, hS⟩

/-- **Normalisation from at most one partner** (`Staging.EveryClauseInClass`). Let `Φ` be located
on `A`, with at most one partner for each literal with a symbol of `A`, and with finitely many
clauses: some list holds every index. Then every clause of `Φ` is the clause of an instance of an
interaction accepted on `A` under structural maximality.

The interaction has as instances the clauses joined to the given one by chains of partners, each
once, and links each pair of partners among them once. It is admissible: no occurrence is in two
links since each literal has at most one partner, and its instances are connected along the
chains. It is solvable since the programme is located (`Located.solvable`), and complete since
the partner of each of its literals is one of its occurrences, and is linked to it. -/
theorem Located.everyClauseInClass {L : Locations Symbol} (hloc : Located L Φ A)
    (hone : Staging.AtMostOnePartner Φ A) (hfin : ∃ is : List ι, ∀ i, i ∈ is) :
    Staging.EveryClauseInClass Φ A := by
  classical
  intro i₀
  obtain ⟨is, his⟩ := hfin
  obtain ⟨cs, hnd, hcs⟩ := exists_nodup_filter (JoinedByPartners Φ A i₀) is
  have hmem : ∀ j, j ∈ cs ↔ JoinedByPartners Φ A i₀ j :=
    fun j => (hcs j).trans ⟨And.right, fun h => ⟨his j, h⟩⟩
  obtain ⟨ls, hlnd, hls⟩ := exists_nodup_filter
    (fun l : Link => PartnersIn Φ A cs l.1 l.2 ∧ slot l.1.inst l.1.pos < slot l.2.inst l.2.pos)
    (((⟨cs, []⟩ : Interaction ι).occurrences Φ).flatMap fun o =>
      ((⟨cs, []⟩ : Interaction ι).occurrences Φ).map fun o' => (o, o'))
  have hlinks : ∀ l : Link, l ∈ ls ↔
      PartnersIn Φ A cs l.1 l.2 ∧ slot l.1.inst l.1.pos < slot l.2.inst l.2.pos := by
    intro l
    refine (hls l).trans ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨h₁, h₂⟩ := h.1.occurrences_mem
    exact List.mem_flatMap.2 ⟨l.1, h₁, List.mem_map.2 ⟨l.2, h₂, rfl⟩⟩
  have hlinked : ∀ {o o' : Occurrence}, PartnersIn Φ A cs o o' → (o, o') ∈ ls ∨ (o', o) ∈ ls := by
    intro o o' h
    rcases Nat.lt_trichotomy (slot o.inst o.pos) (slot o'.inst o'.pos) with hlt | heq | hgt
    · exact Or.inl ((hlinks _).2 ⟨h, hlt⟩)
    · exact absurd (eq_of_slot_eq heq) h.ne
    · exact Or.inr ((hlinks _).2 ⟨h.symm, hgt⟩)
  let δ : Interaction ι := ⟨cs, ls⟩
  have hidx : ∀ {j}, JoinedByPartners Φ A i₀ j → ∃ m, cs[m]? = some j :=
    fun hj => List.mem_iff_getElem?.1 ((hmem _).2 hj)
  obtain ⟨k, hk⟩ := hidx JoinedByPartners.refl
  have hklt : k < cs.length := (List.getElem?_eq_some_iff.1 hk).1
  have hreach : ∀ {j}, JoinedByPartners Φ A i₀ j → ∀ m, cs[m]? = some j → δ.Reaches k m := by
    intro j hj
    induction hj with
    | refl =>
        intro m hm
        rw [← (List.Nodup.getElem?_inj hklt hnd).1 (hk.trans hm.symm)]
        exact .refl _
    | @tail j j' p q hj hP ih =>
        intro m' hm'
        obtain ⟨m, hm⟩ := hidx hj
        refine .tail (ih m hm) ?_
        rcases hlinked (o := ⟨m, p⟩) (o' := ⟨m', q⟩) ⟨_, _, hm, hm', hP⟩ with h | h
        · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩
  have hadm : δ.Admissible Φ A := by
    refine ⟨List.ne_nil_of_mem ((hmem i₀).2 .refl), ?_, ?_, ?_⟩
    · intro l hl
      obtain ⟨⟨i, j, hi, hj, a, b, ha, hA, hb, hab⟩, -⟩ := (hlinks l).1 hl
      exact ⟨a, b, literal_eq_some.2 (item_eq_some.2 ⟨i, hi, ha⟩),
        literal_eq_some.2 (item_eq_some.2 ⟨j, hj, hb⟩), hA, hab⟩
    · refine endpoints_nodup_iff.2 ⟨fun l hl heq => ?_, hlnd.imp_of_mem fun hl hl' hne => ?_⟩
      · have hlt := ((hlinks l).1 hl).2
        rw [heq] at hlt
        exact Nat.lt_irrefl _ hlt
      · rename_i l l'
        obtain ⟨h, hlt⟩ := (hlinks l).1 hl
        obtain ⟨h', hlt'⟩ := (hlinks l').1 hl'
        refine ⟨fun e => hne ?_, fun e => ?_, fun e => ?_, fun e => hne ?_⟩
        · have h'' : PartnersIn Φ A cs l.1 l'.2 := by rw [e]; exact h'
          exact Prod.ext e (h.unique hone hnd h'')
        · have h'' : PartnersIn Φ A cs l.1 l'.1 := by rw [e]; exact h'.symm
          have h2 : l.2 = l'.1 := h.unique hone hnd h''
          rw [e, h2] at hlt
          exact Nat.lt_asymm hlt hlt'
        · have h'' : PartnersIn Φ A cs l'.1 l.1 := by rw [← e]; exact h.symm
          have h2 : l'.2 = l.1 := h'.unique hone hnd h''
          rw [← e, h2] at hlt'
          exact Nat.lt_asymm hlt hlt'
        · have h'' : PartnersIn Φ A cs l.2 l'.1 := by rw [e]; exact h'.symm
          exact Prod.ext (h.symm.unique hone hnd h'') e
    · intro n hn
      have h0 : 0 < cs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hn
      have hk0 := hreach ((hmem _).1 (List.getElem_mem h0)) 0 (List.getElem?_eq_getElem h0)
      have hkn := hreach ((hmem _).1 (List.getElem_mem hn)) n (List.getElem?_eq_getElem hn)
      exact hk0.symm.trans hkn
  have hcomplete : δ.Complete Φ A .maximal := by
    rintro o a ho ⟨hA, j, q, b, hb, hab⟩
    obtain ⟨i, hi, ha⟩ := item_eq_some.1 (literal_eq_some.1 ho)
    have hP : PartnerAt Φ A i o.pos j q := ⟨a, b, ha, hA, hb, hab⟩
    obtain ⟨m, hm⟩ := hidx (.tail ((hmem i).1 (List.mem_of_getElem? hi)) hP)
    rcases hlinked (o := o) (o' := ⟨m, q⟩) ⟨i, j, hi, hm, hP⟩ with h | h
    · exact mem_endpoints.2 ⟨_, h, Or.inl rfl⟩
    · exact mem_endpoints.2 ⟨_, h, Or.inr rfl⟩
  exact ⟨δ, ⟨hadm, hloc.solvable hadm, hcomplete⟩, (hmem i₀).2 .refl⟩

end Normalisation

/-! ### Located linear programmes -/

/-- If a list holds every index of `ι'`, and `e : ι → ι'` is injective, a list holds every index
of `ι`. -/
theorem exists_list_of_injective {e : ι → ι'} (he : Function.Injective e)
    (h : ∃ is : List ι', ∀ i, i ∈ is) : ∃ is : List ι, ∀ i, i ∈ is := by
  classical
  obtain ⟨is, his⟩ := h
  refine ⟨is.filterMap fun y => if hy : ∃ x, e x = y then some (Classical.choose hy) else none,
    fun x => List.mem_filterMap.2 ⟨e x, his _, ?_⟩⟩
  split
  · next hy => rw [he (Classical.choose_spec hy)]
  · next hy => exact absurd ⟨x, rfl⟩ hy

/-- **At most one partner when no symbol occurs twice with one sign**: if any two places holding
literals with one sign and one symbol are one place, each literal has at most one partner, since
its partners all have its symbol and the other sign. -/
theorem Staging.AtMostOnePartner.of_unique {P : ι → Clause Symbol} {A : Symbol → Prop}
    (h : ∀ j (q : Nat) b j' (q' : Nat) b', (P j)[q]? = some (.literal b) →
      (P j')[q']? = some (.literal b') → b.sign = b'.sign → b.symbol = b'.symbol →
        j = j' ∧ q = q') :
    Staging.AtMostOnePartner P A := by
  intro i p a j q b j' q' b' _ _ hb hb' hab hab'
  refine h j q b j' q' b' hb hb' ?_ (hab.2.1.symm.trans hab'.2.1)
  rw [Sign.ne_iff_eq_flip.1 hab.1, Sign.ne_iff_eq_flip.1 hab'.1]

/-- **A located linear programme** on `A`: it is located on `A`, each of its literals with a symbol
of `A` has at most one partner in it, and it has finitely many clauses. This is the old library's
`Locations.LinearPair` for the union of the pair, in this library's terms. -/
structure LocatedLinear (L : Locations Symbol) (P : ι → Clause Symbol) (A : Symbol → Prop) :
    Prop where
  /-- `P` is located on `A`. -/
  located : Located L P A
  /-- Each literal of `P` with a symbol of `A` has at most one partner in `P`. -/
  atMostOnePartner : Staging.AtMostOnePartner P A
  /-- `P` has finitely many clauses: some list holds every index. -/
  finite : ∃ is : List ι, ∀ i, i ∈ is

namespace LocatedLinear

variable {P : ι → Clause Symbol} {A : Symbol → Prop}

/-- A programme whose clauses are clauses of a located linear programme, at distinct indices, is
located linear. -/
theorem of_injective {Q : ι' → Clause Symbol} (h : LocatedLinear L Q A) {e : ι → ι'}
    (he : Function.Injective e) (hPQ : ∀ i, Q (e i) = P i) : LocatedLinear L P A :=
  ⟨h.located.comp e hPQ, h.atMostOnePartner.of_injective he hPQ,
    exists_list_of_injective he h.finite⟩

/-- **Normalisation** for a located linear programme (`Located.everyClauseInClass`). -/
theorem everyClauseInClass (h : LocatedLinear L P A) : Staging.EveryClauseInClass P A :=
  h.located.everyClauseInClass h.atMostOnePartner h.finite

/-- **The conditions of staging hold when the union is located linear**, with every stage on `A`.
At most one partner in the union gives (Sep); the first part is located linear, so it is
normalising (`everyClauseInClass`), which gives (H2), and located, which gives (Inst)
(`Located.keepsEachPartner`); and (Sep), (H2) and (Inst) give the conditions
(`Staging.ConditionsHold.of_atMostOnePartner`). -/
theorem conditionsHold [DecidableEq Symbol] {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
    (h : LocatedLinear L (Staging.direct Ψ' Ψ) A) : Staging.ConditionsHold Ψ' Ψ A A :=
  have hΨ : LocatedLinear L Ψ A := h.of_injective (fun _ _ e => Sum.inr.inj e) fun _ => rfl
  .of_atMostOnePartner h.atMostOnePartner hΨ.everyClauseInClass
    (hΨ.located.keepsEachPartner hΨ.located
      fun κ => (Execution.rep_accepted Ψ A .maximal κ).admissible)

variable {ι₁ : Type u₁} {ι₂ : Type u₂} {ι₃ : Type u₃} {Φ₁ : ι₁ → Clause Symbol}
  {Φ₂ : ι₂ → Clause Symbol} {Φ₃ : ι₃ → Clause Symbol}

/-- **The union of the left bracketing is located linear when that of the right one is**: they
are one programme, indexed in two ways. -/
theorem bracketing (h : LocatedLinear L (Staging.direct Φ₁ (Sum.elim Φ₂ Φ₃)) A) :
    LocatedLinear L (Staging.direct Φ₃ (Sum.elim Φ₁ Φ₂)) A :=
  h.of_injective
    (e := Sum.elim (fun i => .inr (.inr i)) (Sum.elim Sum.inl fun i => .inr (.inl i)))
    (by rintro (x | x | x) (y | y | y) hxy <;> simp_all) (by rintro (i | i | i) <;> rfl)

end LocatedLinear

/-! ### Item F30: associativity for located linear triples -/

namespace Staging

variable {ι₁ : Type u₁} {ι₂ : Type u₂} {ι₃ : Type u₃} [DecidableEq Symbol]
  {Φ₁ : ι₁ → Clause Symbol} {Φ₂ : ι₂ → Clause Symbol} {Φ₃ : ι₃ → Clause Symbol}
  {A : Symbol → Prop}

/-- **Item F30, associativity on sets.** For three programmes whose union is located linear on
`A`, with every stage on `A`, the staged executions of the two bracketings have the same
resolvents. -/
theorem sameResolvents_bracketings_of_locatedLinear
    (h : LocatedLinear L (direct Φ₁ (Sum.elim Φ₂ Φ₃)) A) :
    Execution.SameResolvents
      (staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal)) A .maximal
      (staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A .maximal)) A .maximal :=
  sameResolvents_bracketings h.conditionsHold h.bracketing.conditionsHold

/-- **Item F30, associativity on counts.** For three programmes whose union is located linear on
`A`, when the union has finitely many classes, the staged executions of the two bracketings have
the same counts. -/
theorem sameCounts_bracketings_of_locatedLinear
    (h : LocatedLinear L (direct Φ₁ (Sum.elim Φ₂ Φ₃)) A)
    (hU : Execution.FiniteClasses (direct Φ₁ (Sum.elim Φ₂ Φ₃)) A .maximal) :
    Execution.SameCounts
      (staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) A .maximal)) A .maximal
      (staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) A .maximal)) A .maximal :=
  sameCounts_bracketings_of_finiteClasses h.conditionsHold h.bracketing.conditionsHold hU

end Staging

end TranscendentalSyntax
