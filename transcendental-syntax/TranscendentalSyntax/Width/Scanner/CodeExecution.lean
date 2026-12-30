import TranscendentalSyntax.Width.Scanner.Codes
import TranscendentalSyntax.Width.Scanner.Classes
import TranscendentalSyntax.Interactions.Transfer
import TranscendentalSyntax.Interactions.LinkEnds

/-!
# Ground codes: part (2), the execution

Theorem 3.5 "Ground codes" (RES-210) of Paper IV (Resources), Section 3.3, part (2), with its proof
(Appendix A.2): "Executed on {e}, under completeness, they have exactly one class of accepted
interactions. That class is a path through 5 · 2^D - 2 instances, and its residual is E_fine with
the same replacements in its two records: a balanced flow of rank 2^D, with the weight 1." The
construction is in `Width/Scanner/Codes.lean`; the weight `1` is in the package
(`Contraction.QuantitativeZeta.codes_groupoidWeight_one`).

* **The replacement on items** (`codeItem`): the replacement "keeps the symbols of the literals".
  A literal keeps its sign and symbol and has its argument recoded; the clause of a flow becomes
  the clause of its new flow. That the replacement "is one to one on the flows" is `codeFlow_inj`
  in `Width/Scanner/CodeInjectivity.lean`; the proof here does not use it, as the interactions
  correspond through the index type `Source D` that the new flows share with the scanner (reading
  (R7)).
* **Records under substitution** (`recode_subst`, `recode_subst_iff`): "as the replacements are
  ground". When the ballast of the level of a record is ground, recoding commutes with
  substitution on the record. With an injective `nm` as well, two records whose levels have
  ground ballasts, recoded, have equal instances exactly when the records do: a code tells the
  phase and the level apart as the phase symbol does, and a record's ballast is fixed by its level.
* **The items of the scanner** (`source_items`): every item of a flow of `σ_D` is a literal whose
  argument is a record of a level at most `D` (`source_records`).
* **Instance for instance and link for link** (`codes_item`): "the interactions of the new flows
  correspond to those of the scanner, instance for instance and link for link". The new flows
  have the index type of the scanner, so an interaction of one is an interaction of the other;
  at each occurrence it has the replaced item.
* **The same unifiers** (`codes_solves_iff`): "with the same unifiers". A substitution solves the
  equations of an interaction for the new flows exactly when it solves them for the scanner.
* **Accepted together** (`codes_accepted_iff`): "corresponding interactions are accepted on {e}
  under completeness together". Admissibility keeps its links and its symbols, complementarity
  holds together by `recode_subst_iff`, and completeness reads the same symbols.
* **The residual with the same replacements** (`codes_resolventWith`, `instanceOf_codeItem`):
  "the residual of a new interaction is that of the old one with the same replacements". Under
  any substitution, the resolvent for the new flows is the scanner's, item by item replaced; and
  the replacement keeps instances, so it keeps variants, between clauses of record literals.
* **Balanced, of rank `2^D`** (`codes_balanced`): "the residual keeps the rank 2^D, as no variable
  moves". Both records of `E_fine` are of the level `0`, and recoding keeps their variables, their
  depths and linearity (`recode_record`).
* **Part (2)** (`codes_execution`): "Theorem 3.3(2) gives (2)". One class of accepted
  interactions (`scanner_one_class`); each a path through `5 · 2^D - 2` instances
  (`accepted_path`) with no automorphism but the identity (`accepted_rigid`); the residual of the
  class is a variant of `E_fine` replaced (`public_isomorphic`, `public_resolvent_variant`), a
  balanced flow of rank `2^D`. Theorem 3.3(2) is `scanner_execution`; the proof uses the lemmas
  named here rather than that theorem.

Readings.

* (R7) The new flows are those of part (1), indexed by the flows of the scanner (reading (R2)):
  their programme is `programme fun f : Source D => codeFlow nm β f.val`, on the index type
  `Source D` of Theorem 3.3(2). "Executed on {e}, under completeness" is, as there, the
  selection `selected` of the hidden symbol `p` and the closed completion `.closed`. The
  correspondence between the interactions of the two programmes comes from this shared index
  type; that the replacement is one to one on the flows is `codeFlow_inj`
  (`Width/Scanner/CodeInjectivity.lean`), which the proof here does not use.
* (R8) The hypotheses are those the proof uses: `nm` injective, so that the three new symbols
  are distinct (reading (R1) without the condition on the seven symbols, which part (2) does not
  use), and the ballasts `β i` ground for `i ≤ D`, the levels of the records of `σ_D` (reading
  (R5) on those levels); (a) and (b) are instances (`codes_instances`). `D ≥ 1` is not used.
* (R9) "That class is a path through 5 · 2^D - 2 instances": every accepted interaction of the
  class has an order `x` of its instances whose links are exactly those from each instance to the
  next, with no link from the last back to the first; it reads the public word of `σ_D` from
  `entry D` to `exit D` and has `5 · 2^D - 2` instances, as in Theorem 3.3(2); its only
  automorphism is the identity.
* (R10) "its residual is E_fine with the same replacements in its two records": the residual of
  the class is, up to renaming and order (`Clause.Variant`), the clause of
  `codeFlow nm β (fineFlow D)`; "a balanced flow of rank 2^D" reads as in part (1) (reading (R3)).

Uses, from the core: `Term` with `pair`, `symbol` and `var`, `Term.pair.inj`,
`Term.symbol.inj`, `Term.vars`, `Term.subst`, `Term.rename`, `Term.subst_pair`,
`Term.subst_symbol`, `Term.subst_rename`, `Term.subst_of_vars_eq_nil`, `ResourceOverlay.nodes`;
`Literal` with `sign`, `symbol` and `arg`, `Literal.subst`, `Literal.subst_arg`,
`Literal.Complementary`, `Item` with `term` and `literal`, `Item.subst`, `Item.rename`, `Clause`,
`Clause.subst`, `Clause.InstanceOf`, `Clause.Variant`, `Clause.Variant.symm`,
`Clause.Variant.trans`; `Interaction` with `instances`; `Link`; `Occurrence` with `inst`; `slot`;
`Interaction.item`, `Interaction.literal`, `Interaction.argument`, `Interaction.equations`,
`Interaction.unlinked`, `Interaction.resolventWith`, `Interaction.resolvent`,
`Interaction.item_eq_some`, `Interaction.literal_eq_some`, `Interaction.solves_equations_iff`,
`Interaction.Solvable`, `Interaction.solvable_iff_unifier`, `Interaction.unifier_principal`,
`Interaction.resolventWith_variant`, `Interaction.Iso` with `toFun`,
`Interaction.Iso.resolvent_variant`, `Interaction.Accepted` with `admissible`, `solvable` and
`complete`, `Interaction.Admissible.nonempty`, `Interaction.Admissible.complementary`,
`Interaction.Admissible.disjoint`, `Interaction.Admissible.connected`, `Interaction.Complete`,
`Completion` with `closed`, `Completion.Requires`; `FiniteUnification.Solves`,
`FiniteUnification.Principal`; `Execution`, `Execution.OneClass`, `Execution.rep_accepted`,
`Execution.resolvent`; `ResourceOverlay.Linear`; `ResourceClosure.Profile`;
`ResourceInteraction.Flow` with `left` and `right`, `ResourceInteraction.Flow.clause`,
`ResourceInteraction.programme`, `ResourceInteraction.Order`, `ResourceInteraction.Edge`; and,
from the scanner (`ResourceScanner`): `Phase` with `enter` and `done`, `Sym` with `stop`, `T`,
`padN`, `nodes_pad`, `subst_pad`, `record`, `subst_record`, `source_records`,
`Source`, `selected`, `fullTree`, `fineFlow`, `entry`, `exit`, `publicWord`, `readFlow`,
`wordFrom`, `flowRank`, `fineFlow_balanced`, `fineFlow_rank`, `scanner_one_class`,
`accepted_path`, `accepted_rigid`, `public_isomorphic`, `public_resolvent_variant`, `phaseCode`,
`recode`, `codeFlow`, `recode_record`.
-/

namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceInteraction ResourcePath ResourceOverlay ResourceClosure FiniteUnification

/-! ## The replacement on items and records -/

/-- **The replacement on an item** (proof of Theorem 3.5(2): the replacement "keeps the symbols of
the literals"): a literal keeps its sign and its symbol and has its argument recoded; a term stays
as it is. The clause of a flow, replaced, is the clause of its new flow. That the replacement is
one to one on the flows is `codeFlow_inj` (`Width/Scanner/CodeInjectivity.lean`); the
interactions correspond through the shared index type `Source D` (reading (R7)). -/
def codeItem (nm : Phase → Sym) (β : Nat → T) : Item Sym → Item Sym
  | .term t => .term t
  | .literal a => .literal ⟨a.sign, a.symbol, recode nm β a.arg⟩

/-- **Recoding commutes with substitution on a record** (proof of Theorem 3.5(2): "as the
replacements are ground"): when the ballast `β i` of the level of a record is ground, recoding the
record and then substituting gives what substituting and then recoding gives, an instance of a
record being a record of the same level (`subst_record`). -/
theorem recode_subst (nm : Phase → Sym) {β : Nat → T} {i : Nat} (hβ : (β i).vars = [])
    (D : Nat) (q : Phase) (F C : T) (ρ : Nat → T) :
    (recode nm β (record D i q F C)).subst ρ = recode nm β ((record D i q F C).subst ρ) := by
  rw [subst_record]
  show Term.subst ρ (.pair (phaseCode nm q i) (.pair (β i) (.pair (padN (2*D+i) F)
      (padN (2*D-2*i) C)))) = .pair (phaseCode nm q i) (.pair (β i) (.pair (padN (2*D+i)
      (F.subst ρ)) (padN (2*D-2*i) (C.subst ρ))))
  simp only [phaseCode, Term.subst_pair, Term.subst_symbol, subst_pad,
    Term.subst_of_vars_eq_nil hβ]

/-- **Recoded records unify exactly when the records do** (proof of Theorem 3.5(2): "with the same
unifiers"): for an injective `nm`, two records whose levels `i` and `i'` have ground ballasts,
recoded, have equal instances under `ρ` and `τ` exactly when the records do. The code
`(nm q, pad^i(stop))` tells the phase and the level apart as the symbol `tag q i` does, and the
ballast of a record is fixed by its level. -/
theorem recode_subst_iff {nm : Phase → Sym} (hnm : Function.Injective nm) {β : Nat → T}
    (D : Nat) {i i' : Nat} (hβ : (β i).vars = []) (hβ' : (β i').vars = []) {q q' : Phase}
    {F C F' C' : T} (ρ τ : Nat → T) :
    (recode nm β (record D i q F C)).subst ρ = (recode nm β (record D i' q' F' C')).subst τ ↔
      (record D i q F C).subst ρ = (record D i' q' F' C').subst τ := by
  rw [recode_subst nm hβ, recode_subst nm hβ', subst_record, subst_record]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  obtain ⟨hc, hb⟩ := Term.pair.inj h
  obtain ⟨-, hW⟩ := Term.pair.inj hb
  obtain ⟨hs, hp⟩ := Term.pair.inj hc
  have hi : i = i' := by
    have := congrArg nodes hp
    rw [nodes_pad, nodes_pad] at this
    omega
  subst hi
  obtain rfl := hnm (Term.symbol.inj hs)
  exact congrArg (Term.pair _) (congrArg (Term.pair _) hW)

/-- **Every item of a flow of the scanner is a literal whose argument is a record** of `σ_D`, of a
level at most `D` (`source_records`). -/
theorem source_items {D : Nat} {δ : Interaction (Source D)} {o : Occurrence} {x : Item Sym}
    (h : δ.item (programme Subtype.val) o = some x) :
    ∃ a i q F C, x = .literal a ∧ a.arg = record D i q F C ∧ i ≤ D := by
  obtain ⟨f, -, hk⟩ := Interaction.item_eq_some.mp h
  obtain ⟨-, -, ⟨i, q, F, C, hi, hl, -⟩, ⟨i', q', F', C', hi', hr, -⟩⟩ :=
    source_records f.property
  have hx : x ∈ (f.val).clause := List.mem_of_getElem? hk
  simp only [Flow.clause, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨_, i, q, F, C, rfl, hl, hi⟩
  · exact ⟨_, i', q', F', C', rfl, hr, hi'⟩

/-! ## The interactions -/

/-- **Instance for instance and link for link** (proof of Theorem 3.5(2): "the interactions of the
new flows correspond to those of the scanner"): with each flow replaced by its new flow, an
interaction has at each occurrence the replaced item, and the literal with its argument
recoded. -/
theorem codes_item (nm : Phase → Sym) (β : Nat → T) {ι : Type} (F : ι → Flow Sym)
    (δ : Interaction ι) (o : Occurrence) :
    δ.item (programme fun i => codeFlow nm β (F i)) o =
        (δ.item (programme F) o).map (codeItem nm β) ∧
      δ.literal (programme fun i => codeFlow nm β (F i)) o =
        (δ.literal (programme F) o).map fun a => ⟨a.sign, a.symbol, recode nm β a.arg⟩ := by
  have hi : δ.item (programme fun i => codeFlow nm β (F i)) o =
      (δ.item (programme F) o).map (codeItem nm β) := by
    have hc : ∀ i, programme (fun i => codeFlow nm β (F i)) i =
        (programme F i).map (codeItem nm β) := fun _ => rfl
    simp only [Interaction.item, hc, List.getElem?_map]
    cases δ.instances[o.inst]? <;> rfl
  refine ⟨hi, ?_⟩
  unfold Interaction.literal
  rw [hi]
  cases δ.item (programme F) o with
  | none => rfl
  | some x => cases x <;> rfl

/-- **The same unifiers** (proof of Theorem 3.5(2): "with the same unifiers"): for an injective
`nm` and the ballasts of the levels `i ≤ D` ground, a substitution solves the equations of an
interaction for the new flows exactly when it solves those of the same interaction for the
scanner. -/
theorem codes_solves_iff {nm : Phase → Sym} (hnm : Function.Injective nm) {β : Nat → T}
    {D : Nat} (hβ : ∀ i ≤ D, (β i).vars = []) (δ : Interaction (Source D)) (ρ : Nat → T) :
    Solves (δ.equations (programme fun f : Source D => codeFlow nm β f.val)) ρ ↔
      Solves (δ.equations (programme Subtype.val)) ρ := by
  have harg : ∀ o, δ.argument (programme fun f : Source D => codeFlow nm β f.val) o =
      (δ.literal (programme Subtype.val) o).map
        fun a => (recode nm β a.arg).rename (slot o.inst) := by
    intro o
    simp only [Interaction.argument, (codes_item nm β (Subtype.val : Source D → Flow Sym) δ o).2,
      Option.map_map]
    rfl
  rw [Interaction.solves_equations_iff, Interaction.solves_equations_iff]
  simp only [harg]
  simp only [Interaction.argument]
  refine forall₂_congr fun l _ => ?_
  rcases h1 : δ.literal (programme Subtype.val) l.1 with _ | a
  · simp
  rcases h2 : δ.literal (programme Subtype.val) l.2 with _ | b
  · simp
  obtain ⟨a', i, q, F, C, ea, ha, hi⟩ := source_items (Interaction.literal_eq_some.mp h1)
  obtain ⟨b', i', q', F', C', eb, hb, hi'⟩ := source_items (Interaction.literal_eq_some.mp h2)
  cases ea
  cases eb
  constructor
  · intro h s t hs ht
    simp only [Option.map_some, Option.some.injEq] at hs ht
    subst hs ht
    have e := h ((recode nm β a.arg).rename (slot l.1.inst))
      ((recode nm β b.arg).rename (slot l.2.inst)) rfl rfl
    rw [Term.subst_rename, Term.subst_rename, ha, hb] at e
    rw [Term.subst_rename, Term.subst_rename, ha, hb]
    exact (recode_subst_iff hnm D (hβ i hi) (hβ i' hi') _ _).1 e
  · intro h s t hs ht
    simp only [Option.map_some, Option.some.injEq] at hs ht
    subst hs ht
    have e := h (a.arg.rename (slot l.1.inst)) (b.arg.rename (slot l.2.inst)) rfl rfl
    rw [Term.subst_rename, Term.subst_rename, ha, hb] at e
    rw [Term.subst_rename, Term.subst_rename, ha, hb]
    exact (recode_subst_iff hnm D (hβ i hi) (hβ i' hi') _ _).2 e

/-- **Accepted together** (proof of Theorem 3.5(2): "corresponding interactions are accepted on
{e} under completeness together"): for an injective `nm` and the ballasts of the levels `i ≤ D`
ground, an interaction is accepted for the new flows exactly when it is accepted for the
scanner. -/
theorem codes_accepted_iff {nm : Phase → Sym} (hnm : Function.Injective nm) {β : Nat → T}
    {D : Nat} (hβ : ∀ i ≤ D, (β i).vars = []) (δ : Interaction (Source D)) :
    δ.Accepted (programme fun f : Source D => codeFlow nm β f.val) selected .closed ↔
      δ.Accepted (programme Subtype.val) selected .closed := by
  have hl := fun o => (codes_item nm β (Subtype.val : Source D → Flow Sym) δ o).2
  have hrec : ∀ o a, δ.literal (programme Subtype.val) o = some a →
      ∃ i q F C, a.arg = record D i q F C ∧ i ≤ D := by
    intro o a h
    obtain ⟨a', i, q, F, C, he, ha, hi⟩ := source_items (Interaction.literal_eq_some.mp h)
    cases he
    exact ⟨i, q, F, C, ha, hi⟩
  have hc : ∀ l : Link,
      (∃ a b, δ.literal (programme fun f : Source D => codeFlow nm β f.val) l.1 = some a ∧
        δ.literal (programme fun f : Source D => codeFlow nm β f.val) l.2 = some b ∧
        selected a.symbol ∧ a.Complementary b) ↔
      (∃ a b, δ.literal (programme Subtype.val) l.1 = some a ∧
        δ.literal (programme Subtype.val) l.2 = some b ∧ selected a.symbol ∧
        a.Complementary b) := by
    intro l
    simp only [hl, Option.map_eq_some_iff]
    constructor
    · rintro ⟨_, _, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hs, hn, hf, ρ, τ, he⟩
      obtain ⟨i, q, F, C, hra, hi⟩ := hrec _ a ha
      obtain ⟨i', q', F', C', hrb, hi'⟩ := hrec _ b hb
      refine ⟨a, b, ha, hb, hs, hn, hf, ρ, τ, ?_⟩
      change (recode nm β a.arg).subst ρ = (recode nm β b.arg).subst τ at he
      rw [hra, hrb] at he ⊢
      exact (recode_subst_iff hnm D (hβ i hi) (hβ i' hi') ρ τ).1 he
    · rintro ⟨a, b, ha, hb, hs, hn, hf, ρ, τ, he⟩
      obtain ⟨i, q, F, C, hra, hi⟩ := hrec _ a ha
      obtain ⟨i', q', F', C', hrb, hi'⟩ := hrec _ b hb
      refine ⟨_, _, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hs, hn, hf, ρ, τ, ?_⟩
      change (recode nm β a.arg).subst ρ = (recode nm β b.arg).subst τ
      rw [hra, hrb] at he ⊢
      exact (recode_subst_iff hnm D (hβ i hi) (hβ i' hi') ρ τ).2 he
  have hk : δ.Complete (programme fun f : Source D => codeFlow nm β f.val) selected .closed ↔
      δ.Complete (programme Subtype.val) selected .closed := by
    simp only [Interaction.Complete, Completion.Requires, hl, Option.map_eq_some_iff]
    constructor
    · intro h o a ha hs
      exact h o _ ⟨a, ha, rfl⟩ hs
    · rintro h o _ ⟨a, ha, rfl⟩ hs
      exact h o a ha hs
  have hs : δ.Solvable (programme fun f : Source D => codeFlow nm β f.val) ↔
      δ.Solvable (programme Subtype.val) :=
    exists_congr fun ρ => codes_solves_iff hnm hβ δ ρ
  constructor
  · intro h
    exact ⟨⟨h.admissible.nonempty, fun l hl' => (hc l).1 (h.admissible.complementary l hl'),
      h.admissible.disjoint, h.admissible.connected⟩, hs.1 h.solvable, hk.1 h.complete⟩
  · intro h
    exact ⟨⟨h.admissible.nonempty, fun l hl' => (hc l).2 (h.admissible.complementary l hl'),
      h.admissible.disjoint, h.admissible.connected⟩, hs.2 h.solvable, hk.2 h.complete⟩

/-! ## The residual -/

/-- **The residual with the same replacements** (proof of Theorem 3.5(2): "as the replacements are
ground, the residual of a new interaction is that of the old one with the same replacements"):
with the ballasts of the levels `i ≤ D` ground, the resolvent of an interaction for the new
flows, under any substitution, is its resolvent for the scanner, item by item replaced. -/
theorem codes_resolventWith (nm : Phase → Sym) {β : Nat → T} {D : Nat}
    (hβ : ∀ i ≤ D, (β i).vars = []) (δ : Interaction (Source D)) (μ : Nat → T) :
    δ.resolventWith (programme fun f : Source D => codeFlow nm β f.val) μ =
      (δ.resolventWith (programme Subtype.val) μ).map (codeItem nm β) := by
  have hu : δ.unlinked (programme fun f : Source D => codeFlow nm β f.val) =
      δ.unlinked (programme Subtype.val) := rfl
  unfold Interaction.resolventWith
  rw [hu, List.map_filterMap]
  congr 1
  funext o
  rw [(codes_item nm β (Subtype.val : Source D → Flow Sym) δ o).1]
  rcases h : δ.item (programme Subtype.val) o with _ | x
  · rfl
  · obtain ⟨a, i, q, F, C, rfl, ha, hi⟩ := source_items h
    simp only [Option.map_some, codeItem, Item.rename, Item.subst, Literal.subst, ha]
    rw [recode_subst nm (hβ i hi), subst_record, recode_subst nm (hβ i hi)]

/-- **The replacement keeps instances** between clauses of record literals: if every item of `c`
is a literal whose argument is a record of `σ_D`, of a level at most `D`, and the ballasts of
those levels are ground, then an instance `c'` of `c` gives, with the same substitution, the
instance `c'` replaced of `c` replaced. -/
theorem instanceOf_codeItem (nm : Phase → Sym) {β : Nat → T} {D : Nat}
    (hβ : ∀ i ≤ D, (β i).vars = []) {c c' : Clause Sym}
    (hc : ∀ x ∈ c, ∃ a i q F C, x = .literal a ∧ a.arg = record D i q F C ∧ i ≤ D)
    (h : Clause.InstanceOf c c') :
    Clause.InstanceOf (c.map (codeItem nm β)) (c'.map (codeItem nm β)) := by
  obtain ⟨ρ, hρ⟩ := h
  refine ⟨ρ, ?_⟩
  have e : Clause.subst ρ (c.map (codeItem nm β)) = (c.subst ρ).map (codeItem nm β) := by
    simp only [Clause.subst, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨a, i, q, F, C, rfl, ha, hi⟩ := hc x hx
    simp only [Function.comp_apply, codeItem, Item.subst, Literal.subst, ha]
    rw [recode_subst nm (hβ i hi)]
  rw [e]
  exact hρ.map _

/-- **`E_fine` replaced is balanced, of rank `2^D`** (Theorem 3.5(2): "a balanced flow of rank
2^D"; proof: "the residual keeps the rank 2^D, as no variable moves"): both records of `E_fine` are
of the level `0`, so with a ground ballast at that level their recoded forms keep the variables,
the depths and linearity (`recode_record`). -/
theorem codes_balanced (nm : Phase → Sym) {β : Nat → T} (hβ : (β 0).vars = []) (D : Nat) :
    Linear (codeFlow nm β (fineFlow D)).left ∧ Linear (codeFlow nm β (fineFlow D)).right ∧
      Profile (codeFlow nm β (fineFlow D)).left (codeFlow nm β (fineFlow D)).right ∧
      flowRank (codeFlow nm β (fineFlow D)) = 2^D := by
  obtain ⟨hl, hr, hp, -, -⟩ := fineFlow_balanced D
  obtain ⟨vl, ml, ll⟩ := recode_record nm D 0 hβ .enter (fullTree D 0) (.symbol .stop)
  obtain ⟨vr, mr, lr⟩ := recode_record nm D 0 hβ .done (fullTree D 0) (.symbol .stop)
  refine ⟨ll.2 hl, lr.2 hr, fun g => (ml g 0).trans ((hp g).trans (mr g 0).symm), ?_⟩
  show ((recode nm β (record D 0 .enter (fullTree D 0) (.symbol .stop))).vars ++
    (recode nm β (record D 0 .done (fullTree D 0) (.symbol .stop))).vars).eraseDups.length = 2^D
  rw [vl, vr]
  exact fineFlow_rank D

/-! ## Part (2) -/

/-- **Theorem 3.5(2), "Ground codes"** (RES-210, Paper IV, Section 3.3): for an injective `nm` and
ballasts ground at the levels `i ≤ D` of the records of `σ_D` (reading (R8)), the new flows,
executed on `{e}` under completeness, have exactly one class of accepted interactions; each
accepted interaction is a path through `5 · 2^D - 2` instances that reads the public word, with
no automorphism but the identity (reading (R9)); the residual of that one class is `E_fine` with
the same replacements in its two records (reading (R10)); and that flow is balanced, of rank
`2^D`. The weight `1` is in the package (`codes_groupoidWeight_one`). -/
theorem codes_execution {nm : Phase → Sym} (hnm : Function.Injective nm) {β : Nat → T}
    (D : Nat) (hβ : ∀ i ≤ D, (β i).vars = []) :
    Execution.OneClass (programme fun f : Source D => codeFlow nm β f.val) selected .closed ∧
    (∀ δ : Interaction (Source D),
      δ.Accepted (programme fun f : Source D => codeFlow nm β f.val) selected .closed →
      (∃ d x, Order δ d x ∧ ¬ Edge δ (x d) (x 0) ∧
        wordFrom (fun j => readFlow δ (x j)) 0 d = publicWord D ∧
        readFlow δ (x 0) = entry D ∧ readFlow δ (x d) = exit D ∧
        δ.instances.length + 2 = 5 * 2^D) ∧
      ∀ e : Interaction.Iso δ δ, ∀ n < δ.instances.length, e.toFun n = n) ∧
    (∀ κ : Execution (programme fun f : Source D => codeFlow nm β f.val) selected .closed,
      Clause.Variant (Execution.resolvent _ selected .closed κ)
        (codeFlow nm β (fineFlow D)).clause) ∧
    (Linear (codeFlow nm β (fineFlow D)).left ∧ Linear (codeFlow nm β (fineFlow D)).right ∧
      Profile (codeFlow nm β (fineFlow D)).left (codeFlow nm β (fineFlow D)).right ∧
      flowRank (codeFlow nm β (fineFlow D)) = 2^D) := by
  have hacc := fun δ => codes_accepted_iff hnm hβ (D := D) δ
  -- every accepted interaction for the new flows has the residual `E_fine` replaced
  have hres : ∀ δ : Interaction (Source D),
      δ.Accepted (programme fun f : Source D => codeFlow nm β f.val) selected .closed →
      Clause.Variant (δ.resolvent (programme fun f : Source D => codeFlow nm β f.val))
        (codeFlow nm β (fineFlow D)).clause := by
    intro δ ha'
    have ha := (hacc δ).1 ha'
    obtain ⟨μ, hμ⟩ := Interaction.solvable_iff_unifier.mp ha'.solvable
    obtain ⟨ν, hν⟩ := Interaction.solvable_iff_unifier.mp ha.solvable
    have hμ' := Interaction.unifier_principal hμ
    have hμP : Principal (δ.equations (programme Subtype.val)) μ :=
      ⟨(codes_solves_iff hnm hβ δ μ).1 hμ'.1,
        fun ρ hρ => hμ'.2 ρ ((codes_solves_iff hnm hβ δ ρ).2 hρ)⟩
    have hv : Clause.Variant (δ.resolventWith (programme Subtype.val) μ) (fineFlow D).clause := by
      obtain ⟨e⟩ := public_isomorphic D δ ha
      have h3 := (e.resolvent_variant (programme Subtype.val)).symm.trans
        (public_resolvent_variant D)
      simp only [Interaction.resolvent, hν, Option.getD_some] at h3
      exact (Interaction.resolventWith_variant hμP (Interaction.unifier_principal hν)).trans h3
    have hr : ∀ x ∈ δ.resolventWith (programme Subtype.val) μ,
        ∃ a i q F C, x = .literal a ∧ a.arg = record D i q F C ∧ i ≤ D := by
      intro x hx
      obtain ⟨o, -, hox⟩ := List.mem_filterMap.mp hx
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hox
      obtain ⟨a, i, q, F, C, rfl, ha, hi⟩ := source_items hy
      refine ⟨_, i, q, (F.subst fun v => .var (slot o.inst v)).subst μ,
        (C.subst fun v => .var (slot o.inst v)).subst μ, rfl, ?_, hi⟩
      show ((a.subst fun v => .var (slot o.inst v)).subst μ).arg = _
      rw [Literal.subst_arg, Literal.subst_arg, ha, subst_record, subst_record]
    have hf : ∀ x ∈ (fineFlow D).clause,
        ∃ a i q F C, x = .literal a ∧ a.arg = record D i q F C ∧ i ≤ D := by
      intro x hx
      simp only [Flow.clause, fineFlow, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨_, 0, .enter, fullTree D 0, .symbol .stop, rfl, rfl, Nat.zero_le D⟩
      · exact ⟨_, 0, .done, fullTree D 0, .symbol .stop, rfl, rfl, Nat.zero_le D⟩
    have e1 : δ.resolvent (programme fun f : Source D => codeFlow nm β f.val) =
        (δ.resolventWith (programme Subtype.val) μ).map (codeItem nm β) := by
      simp only [Interaction.resolvent, hμ, Option.getD_some]
      exact codes_resolventWith nm hβ δ μ
    rw [e1]
    exact ⟨instanceOf_codeItem nm hβ hr hv.1, instanceOf_codeItem nm hβ hf hv.2⟩
  refine ⟨?_, fun δ ha => ⟨accepted_path D δ ((hacc δ).1 ha),
    accepted_rigid D δ ((hacc δ).1 ha)⟩,
    fun κ => hres _ (Execution.rep_accepted _ selected .closed κ),
    codes_balanced nm (hβ 0 (Nat.zero_le D)) D⟩
  obtain ⟨δ, ha, hiso⟩ := scanner_one_class D
  exact ⟨δ, (hacc δ).2 ha, fun δ' h' => hiso δ' ((hacc δ').1 h')⟩

end ResourceScanner
end TranscendentalSyntax
