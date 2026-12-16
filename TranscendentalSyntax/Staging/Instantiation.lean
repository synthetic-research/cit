import TranscendentalSyntax.Staging.Conditions
import TranscendentalSyntax.Staging.Contraction
import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Execution.Degree
import TranscendentalSyntax.Interactions.Interaction
import TranscendentalSyntax.Interactions.Invariance
import TranscendentalSyntax.Interactions.Literals
import TranscendentalSyntax.Interactions.Occurrences
import TranscendentalSyntax.Interactions.Slots
import TranscendentalSyntax.Interactions.Solvability
import TranscendentalSyntax.Interactions.Transfer
import TranscendentalSyntax.Terms.Unification.PrincipalRenaming
import TranscendentalSyntax.Terms.Unification.PrincipalUnifier
import TranscendentalSyntax.Terms.Term

/-!
# Instantiation, the separation of variables and the ground case

The paper's conditions (L1) and (L2) (`KeepsPartners`, `FindsPartners`, in
`Staging/Conditions.lean`) speak of the resolvents of the first stage. This module states the
paper's conditions on the first part alone (Definition 4.14, `def:inst`) and proves that they give
(L1) and (L2). The setting is the one of `Staging/Conditions.lean`: the first part
`Ψ : ι → Clause Symbol`, the rest `Ψ' : ι' → Clause Symbol`, pieces `rep : K → Interaction ι`,
first-stage symbols `A` and second-stage symbols `C`.

The conditions:

* `InPieces Ψ' Ψ rep C`, the paper's (H2′), written (H2) here: every clause of `Ψ` with a literal
  of a symbol of `C` that is complementary to a literal of `Ψ'` is the clause of an instance of some
  piece.
* `KeepsEachPartner Ψ' Ψ rep C`, the paper's (Inst). Let `u` be the `p`-th unlinked occurrence of
  a piece, holding a literal `r` with a symbol of `C`. Then the `p`-th item of the piece's
  resolvent is complementary to each literal of `Ψ'` that `r` is complementary to. That item is
  always a literal (`getElem?_resolventWith_literal`).
* `VariablesSeparated Ψ' Ψ A C`, the paper's (Hbr): in no clause of `Ψ` does a variable occur
  both in a literal with a symbol of `C` complementary to a literal of `Ψ'` and in a literal with a
  symbol of `A` complementary to a literal of `Ψ`.
* `Ground Ψ`: `Ψ` has no variables, that is, every substitution fixes each of its items.

The paper's (Sep) is `Separated Ψ' Ψ A` (`Staging/Conditions.lean`), on the literals with a
symbol of `A`.

Proved here, for pieces admissible on `A`:

* **Proposition 4.15** (`prop:instantiation`, item F43 of the paper's appendix on Lean
  declarations): (Sep), (H2) and (Inst) imply (L1) and (L2)
  (`keepsPartners_findsPartners_of_keepsEachPartner`). (L1) is a special case of (Inst)
  (`KeepsEachPartner.keepsPartners`). For (L2) (`KeepsEachPartner.findsPartners`), a literal `r`
  of `Ψ` complementary to a literal of `Ψ'` is unlinked in every piece
  (`not_mem_endpoints_of_hasPartner`): if its symbol is in `A`, (Sep) leaves it no complementary
  literal in `Ψ`; if not, the links of a piece are on symbols of `A`. (H2) puts its clause in a
  piece, and (Inst) makes the item of the resolvent at its place complementary to the literal of
  `Ψ'`. The hypothesis of (L2) that the literal of `Ψ'` has no complementary literal in `Ψ'` is not
  used.
* **Proposition 4.16** (`prop:hbr`, item F44): (Hbr) implies (Inst)
  (`VariablesSeparated.keepsEachPartner`). The equations of a piece come from its links, which
  join literals with a symbol of `A` complementary to literals of `Ψ`; by (Hbr) they use no
  variable of the literal `r` at an unlinked occurrence, renamed by its instance
  (`VariablesSeparated.unused`). A principal unifier can be undone on the variables its equations
  do not use (`FiniteUnification.Principal.undo_unused`, `Terms/Unification/PrincipalRenaming.lean`), so `r`
  is an instance of the item of the resolvent at its place (`subst_subst_eq_of_undo`), and
  complementarity descends from instances (`Literal.Complementary.of_subst`, the paper's Fact 2.3,
  `fact:F1`, item F31). The pieces need not be solvable: the resolvent of a piece that is not
  solvable uses the identity substitution, which is undone trivially.
* **Without variables** (the paper's remark before Corollary 4.17, `cor:ground`, and item F44):
  (Hbr) holds (`Ground.variablesSeparated`), and (Inst) holds directly, for any pieces
  (`Ground.keepsEachPartner`): the item of the resolvent at the place of `r` is `r` itself. So
  (Sep) and (H2) give (L1) and (L2) (`Ground.keepsPartners_findsPartners`), the first step of
  Corollary 4.17.

**The paper's star bracketing** is the case where `K := Execution Ψ A c`,
`rep := Execution.rep Ψ A c`, `A = C` contains every symbol and `c = .maximal`, as in
`Staging/Conditions.lean`. A ray is a literal, a free port of `δ_κ` is an unlinked occurrence
of `rep κ` with its template the literal there, and `u_κ` of the template is the item at the same
position of the resolvent of `rep κ`. "A star labels a vertex of some class" reads: the clause is
the clause of an instance of the representative of some class. With every symbol selected, the
conditions on symbols are vacuous, and each definition is then the paper's condition.

Corollary 4.17 itself, which also needs the surjection of Theorem 4.7 (`thm:surjection`, item
F37), is proved on sets in `Staging/Classification.lean`.
-/

namespace TranscendentalSyntax

universe u u' w v

namespace Staging

open FiniteUnification Interaction

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v}

/-! ### The conditions -/

section Conditions

variable (Ψ' : ι' → Clause Symbol) (Ψ : ι → Clause Symbol)

/-- **(H2)**, the paper's (H2′) (Definition 4.14, `def:inst`). Every clause of `Ψ` with a literal of
a symbol of `C` that is complementary to a literal of `Ψ'` is the clause of an instance of some
piece. In the paper: every star of `Ψ` with a ray dual to a ray of `Ψ'` labels a vertex of some
class of `Ψ`. -/
def InPieces (rep : K → Interaction ι) (C : Symbol → Prop) : Prop :=
  ∀ i (p : Nat) r, (Ψ i)[p]? = some (.literal r) → C r.symbol → HasPartner Ψ' r →
    ∃ k, i ∈ (rep k).instances

/-- **(Hbr)** (Definition 4.14). In no clause of `Ψ` does a variable occur both in a literal with
a symbol of `C` that is complementary to a literal of `Ψ'` and in a literal with a symbol of `A`
that is complementary to a literal of `Ψ`. -/
def VariablesSeparated (A C : Symbol → Prop) : Prop :=
  ∀ i (p q : Nat) r b, (Ψ i)[p]? = some (.literal r) → C r.symbol → HasPartner Ψ' r →
    (Ψ i)[q]? = some (.literal b) → A b.symbol → HasPartner Ψ b →
      ∀ x, Term.Absent x r.arg ∨ Term.Absent x b.arg

variable [DecidableEq Symbol]

/-- **(Inst)** (Definition 4.14). Let `u` be the `p`-th unlinked occurrence of a piece, holding a
literal `r` with a symbol of `C`. Then the `p`-th item of the piece's resolvent is complementary to
each literal of `Ψ'` that `r` is complementary to. In the paper, `r` is the template of a free port
of `δ_κ`, and the item is `u_κ(r)`. -/
def KeepsEachPartner (rep : K → Interaction ι) (C : Symbol → Prop) : Prop :=
  ∀ k (p : Nat) u r a, ((rep k).unlinked Ψ)[p]? = some u → (rep k).literal Ψ u = some r →
    ((rep k).resolvent Ψ)[p]? = some (.literal a) → C r.symbol →
      ∀ j (q : Nat) s, (Ψ' j)[q]? = some (.literal s) → r.Complementary s → a.Complementary s

end Conditions

/-- `Ψ` has no variables: every substitution fixes each item of each of its clauses. -/
def Ground (Ψ : ι → Clause Symbol) : Prop :=
  ∀ i (p : Nat) x, (Ψ i)[p]? = some x → ∀ ρ : Nat → Term Symbol, x.subst ρ = x

/-! ### Literals at linked and unlinked occurrences -/

private theorem literal_subst_var (b : Literal Symbol) : b.subst Term.var = b := by
  cases b
  simp [Literal.subst, Term.subst_id]

/-- **Partners in `Ψ'` stay unlinked.** Under (Sep) on `A`, a literal of `Ψ` that is
complementary to a literal of `Ψ'` is unlinked in every interaction over `Ψ` admissible on `A`. If
its symbol is in `A`, (Sep) leaves it no complementary literal in `Ψ` to be linked to; if not, the
links are on symbols of `A`. -/
theorem not_mem_endpoints_of_hasPartner {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
    {A : Symbol → Prop} (hsep : Separated Ψ' Ψ A) {δ : Interaction ι} (hδ : δ.Admissible Ψ A)
    {o : Occurrence} {r : Literal Symbol} (hr : δ.literal Ψ o = some r)
    (hr' : HasPartner Ψ' r) : o ∉ δ.endpoints := fun ho => by
  obtain ⟨a, ha, hA, hΨ⟩ := hδ.hasPartner_of_mem_endpoints ho
  rw [hr] at ha
  cases ha
  obtain ⟨i, -, hi⟩ := item_eq_some.1 (literal_eq_some.1 hr)
  exact hsep i o.pos _ hi hA hΨ hr'

/-- The `p`-th item of a resolvent, when the `p`-th unlinked occurrence holds a literal `r`, is
the literal `r` renamed by its instance, with the substitution applied. -/
theorem getElem?_resolventWith_literal {P : ι → Clause Symbol} {δ : Interaction ι}
    {μ : Nat → Term Symbol} {p : Nat} {u : Occurrence} {r : Literal Symbol}
    (hu : (δ.unlinked P)[p]? = some u) (hr : δ.literal P u = some r) :
    (δ.resolventWith P μ)[p]? = some (.literal (r.subst fun y => μ (slot u.inst y))) := by
  rw [getElem?_resolventWith, hu, Option.bind_some, itemWith_of_literal hr]

/-! ### Proposition 4.15: (Sep), (H2) and (Inst) give (L1) and (L2) -/

section Instantiation

variable {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol} {rep : K → Interaction ι}
  {A C : Symbol → Prop} [DecidableEq Symbol]

/-- **(Inst) implies (L1)**, as a special case. -/
theorem KeepsEachPartner.keepsPartners (h : KeepsEachPartner Ψ' Ψ rep C) :
    KeepsPartners Ψ' Ψ rep C := by
  rintro k p u r a hu hr ha hC ⟨j, q, s, hs, hrs⟩
  exact ⟨j, q, s, hs, h k p u r a hu hr ha hC j q s hs hrs⟩

/-- **(Sep), (H2) and (Inst) imply (L2)**, for pieces admissible on `A`. Let `s` be a literal of
`Ψ'` with a symbol of `C`, complementary to a literal `r` of `Ψ`. Then `r` is unlinked in every
piece (`not_mem_endpoints_of_hasPartner`), (H2) puts its clause in some piece, and (Inst) makes
the item of that piece's resolvent at the place of `r` complementary to `s`. -/
theorem KeepsEachPartner.findsPartners (h : KeepsEachPartner Ψ' Ψ rep C)
    (hrep : ∀ k, (rep k).Admissible Ψ A) (hsep : Separated Ψ' Ψ A)
    (hin : InPieces Ψ' Ψ rep C) : FindsPartners Ψ' Ψ rep C := by
  rintro j q s hs hC - ⟨i, p, r, hr, hsr⟩
  have hrs := hsr.symm
  have hCr : C r.symbol := hsr.2.1 ▸ hC
  have hr' : HasPartner Ψ' r := ⟨j, q, s, hs, hrs⟩
  obtain ⟨k, hk⟩ := hin i p r hr hCr hr'
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hk
  have hlit : (rep k).literal Ψ ⟨n, p⟩ = some r :=
    literal_eq_some.2 (item_eq_some.2 ⟨i, hn, hr⟩)
  have hun : (⟨n, p⟩ : Occurrence) ∈ (rep k).unlinked Ψ :=
    mem_unlinked.2 ⟨mem_occurrences_of_item_eq_some (literal_eq_some.1 hlit),
      not_mem_endpoints_of_hasPartner hsep (hrep k) hlit hr'⟩
  obtain ⟨p', hp'⟩ := List.mem_iff_getElem?.1 hun
  have hres := getElem?_resolventWith_literal (μ := ((rep k).unifier Ψ).getD .var) hp' hlit
  exact ⟨k, p', _, hres, (h k p' _ r _ hp' hlit hres hCr j q s hs hrs).symm⟩

/-- **Proposition 4.15** (`prop:instantiation`, item F43). (Sep), (H2) and (Inst) imply (L1) and
(L2), for pieces admissible on `A`. -/
theorem keepsPartners_findsPartners_of_keepsEachPartner (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hsep : Separated Ψ' Ψ A) (hin : InPieces Ψ' Ψ rep C)
    (hinst : KeepsEachPartner Ψ' Ψ rep C) :
    KeepsPartners Ψ' Ψ rep C ∧ FindsPartners Ψ' Ψ rep C :=
  ⟨hinst.keepsPartners, hinst.findsPartners hrep hsep hin⟩

end Instantiation

/-! ### Proposition 4.16: (Hbr) gives (Inst) -/

/-- **The template is an instance of the item shown in its place** when the substitution can be
undone on its variables. Let `θ` send `μ (slot n y)` back to `slot n y` for each variable `y` of
the literal `r`. Then `r` is an instance of `r` renamed by instance `n` with `μ` applied, which is
what a resolvent computed with `μ` shows for `r` at an occurrence of instance `n`
(`getElem?_resolventWith_literal`). -/
theorem subst_subst_eq_of_undo {r : Literal Symbol} {μ θ : Nat → Term Symbol} {n : Nat}
    (hθ : ∀ y, ¬ Term.Absent y r.arg → (μ (slot n y)).subst θ = .var (slot n y)) :
    ∃ τ : Nat → Term Symbol, (r.subst fun y => μ (slot n y)).subst τ = r := by
  let back : Nat → Nat := fun v => ((unslot v).map Prod.snd).getD v
  refine ⟨fun v => (θ v).subst fun w => .var (back w), ?_⟩
  have harg : (r.arg.subst fun y => μ (slot n y)).subst
      (fun v => (θ v).subst fun w => .var (back w)) = r.arg := by
    rw [Term.subst_comp]
    conv => rhs; rw [← Term.subst_id r.arg]
    refine Term.subst_congr_of_absent fun y hy => ?_
    rw [← Term.subst_comp, hθ y hy]
    simp [back, unslot_slot]
  obtain ⟨sign, symbol, arg⟩ := r
  simp only [Literal.subst] at harg ⊢
  rw [harg]

section Separation

variable {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol} {rep : K → Interaction ι}
  {A C : Symbol → Prop}

/-- **Under (Hbr), the equations of a piece use no variable of a literal facing `Ψ'`.** Let `δ`
be admissible on `A`, and let the literal `r` at an occurrence `u` of `δ` have a symbol of `C` and
a complementary literal in `Ψ'`. Then no equation of `δ` uses a variable of `r` renamed by `u`'s
instance. An equation comes from a link, whose ends hold literals with a symbol of `A` and a
complementary literal in `Ψ`; at an end in another instance the slots differ, and at an end in
`u`'s instance (Hbr) applies. -/
theorem VariablesSeparated.unused (h : VariablesSeparated Ψ' Ψ A C) {δ : Interaction ι}
    (hδ : δ.Admissible Ψ A) {u : Occurrence} {r : Literal Symbol} (hr : δ.literal Ψ u = some r)
    (hC : C r.symbol) (hr' : HasPartner Ψ' r) {y : Nat} (hy : ¬ Term.Absent y r.arg) :
    Unused (slot u.inst y) (δ.equations Ψ) := by
  obtain ⟨i, hi, hri⟩ := item_eq_some.1 (literal_eq_some.1 hr)
  have key : ∀ o ∈ δ.endpoints, ∀ t, δ.argument Ψ o = some t →
      Term.Absent (slot u.inst y) t := by
    intro o ho t ht
    obtain ⟨b, hb, rfl⟩ := argument_eq_some.1 ht
    refine Term.absent_subst_var fun z hz hzy => ?_
    obtain ⟨hn, hzy'⟩ := slot_inj.1 hzy
    obtain ⟨i', hi', hbi⟩ := item_eq_some.1 (literal_eq_some.1 hb)
    rw [hn, hi] at hi'
    cases hi'
    obtain ⟨b', hb', hA, hΨ⟩ := hδ.hasPartner_of_mem_endpoints ho
    rw [hb] at hb'
    cases hb'
    rcases h i u.pos o.pos r _ hri hC hr' hbi hA hΨ y with hry | hby
    · exact hy hry
    · exact hz (hzy' ▸ hby)
  intro e he
  obtain ⟨l, hl, h₁, h₂⟩ := mem_equations.1 he
  exact ⟨key l.1 (mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩) _ h₁,
    key l.2 (mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩) _ h₂⟩

variable [DecidableEq Symbol]

/-- **Proposition 4.16** (`prop:hbr`, item F44). (Hbr) implies (Inst), for pieces admissible on
`A`, with the library's resolvent. The equations of a piece use no variable of the literal `r` at
an unlinked occurrence (`VariablesSeparated.unused`), so the piece's principal unifier can be
undone on the variables of `r` (`FiniteUnification.Principal.undo_unused`), and `r` is an instance
of the item of the resolvent at its place (`subst_subst_eq_of_undo`). Complementarity descends
from instances (`Literal.Complementary.of_subst`). A piece that is not solvable has the identity
substitution in its resolvent, which is undone trivially, so solvability is not assumed. -/
theorem VariablesSeparated.keepsEachPartner (h : VariablesSeparated Ψ' Ψ A C)
    (hrep : ∀ k, (rep k).Admissible Ψ A) : KeepsEachPartner Ψ' Ψ rep C := by
  intro k p u r a hu hr ha hC j q s hs hrs
  have hr' : HasPartner Ψ' r := ⟨j, q, s, hs, hrs⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Nat → Term Symbol, ∀ y, ¬ Term.Absent y r.arg →
      ((((rep k).unifier Ψ).getD .var) (slot u.inst y)).subst θ = .var (slot u.inst y) := by
    cases hμ : (rep k).unifier Ψ with
    | none => exact ⟨.var, fun _ _ => rfl⟩
    | some μ =>
        obtain ⟨θ, hθ⟩ := (unifier_principal hμ).undo_unused
        exact ⟨θ, fun y hy => hθ _ (h.unused (hrep k) hr hC hr' hy)⟩
  have hres := getElem?_resolventWith_literal (μ := ((rep k).unifier Ψ).getD .var) hu hr
  have ha' := Item.literal.inj (Option.some.inj (ha.symm.trans hres))
  obtain ⟨τ, hτ⟩ := subst_subst_eq_of_undo hθ
  rw [ha']
  refine Literal.Complementary.of_subst (σ := τ) (τ := Term.var) ?_
  rw [hτ, literal_subst_var]
  exact hrs

/-- **(Sep), (H2) and (Hbr) imply (L1) and (L2)**, for pieces admissible on `A`: Propositions
4.15 and 4.16 together. -/
theorem VariablesSeparated.keepsPartners_findsPartners (h : VariablesSeparated Ψ' Ψ A C)
    (hrep : ∀ k, (rep k).Admissible Ψ A) (hsep : Separated Ψ' Ψ A)
    (hin : InPieces Ψ' Ψ rep C) : KeepsPartners Ψ' Ψ rep C ∧ FindsPartners Ψ' Ψ rep C :=
  keepsPartners_findsPartners_of_keepsEachPartner hrep hsep hin (h.keepsEachPartner hrep)

end Separation

/-! ### Without variables -/

section Ground

variable {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol} {rep : K → Interaction ι}
  {A C : Symbol → Prop}

/-- Every substitution fixes a literal of a programme without variables. -/
theorem Ground.literal_subst (h : Ground Ψ) {i : ι} {p : Nat} {r : Literal Symbol}
    (hr : (Ψ i)[p]? = some (.literal r)) (ρ : Nat → Term Symbol) : r.subst ρ = r :=
  Item.literal.inj (h i p _ hr ρ)

/-- **(Hbr) holds without variables**: no variable occurs in `Ψ`. -/
theorem Ground.variablesSeparated (h : Ground Ψ) : VariablesSeparated Ψ' Ψ A C := by
  intro i p _ r _ hr _ _ _ _ _ x
  exact Or.inl (Term.absent_of_forall_subst_eq x fun ρ =>
    congrArg Literal.arg (h.literal_subst hr ρ))

variable [DecidableEq Symbol]

/-- **(Inst) holds without variables**, for any pieces (the paper's remark before Corollary 4.17,
`cor:ground`, and item F44): the item of a piece's resolvent at the place of a literal `r` of `Ψ`
is `r` itself. -/
theorem Ground.keepsEachPartner (h : Ground Ψ) : KeepsEachPartner Ψ' Ψ rep C := by
  intro k p u r a hu hr ha _ j q s _ hrs
  have hres := getElem?_resolventWith_literal (μ := ((rep k).unifier Ψ).getD .var) hu hr
  obtain ⟨i, -, hri⟩ := item_eq_some.1 (literal_eq_some.1 hr)
  rw [h.literal_subst hri] at hres
  have ha' := Item.literal.inj (Option.some.inj (ha.symm.trans hres))
  rw [ha']
  exact hrs

/-- **(Sep) and (H2) imply (L1) and (L2) without variables**, for pieces admissible on `A`: the
first step of the paper's proof of Corollary 4.17 (`cor:ground`). -/
theorem Ground.keepsPartners_findsPartners (h : Ground Ψ) (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hsep : Separated Ψ' Ψ A) (hin : InPieces Ψ' Ψ rep C) :
    KeepsPartners Ψ' Ψ rep C ∧ FindsPartners Ψ' Ψ rep C :=
  keepsPartners_findsPartners_of_keepsEachPartner hrep hsep hin h.keepsEachPartner

end Ground

end Staging

end TranscendentalSyntax
