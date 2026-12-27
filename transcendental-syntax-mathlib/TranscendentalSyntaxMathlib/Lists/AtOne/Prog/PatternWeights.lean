import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Patterns
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Transport

/-!
# The weights through patterns

Paper I (Structure) at main 53df42cb, the first step of the proof of Theorem 6.20 (STR-120),
*The weights through patterns*, for programmes whose clauses carry no groups: when `W` is free
of `H`, every degree of `X` is at least `1` and the values of the residual programme `Z` are
literals, `(X + W)^cp` and `(Pat_{u_Z} + W)^cp` have the same coefficient at every degree and
labelled clause (`gradedWeightedExecution_union_patterns`).

* **Head labels** (`Item.headLabel`, `LabelledItem.byHead`, `LabelledClause.byHeads`,
  `headEmbed`). The head label of a literal `f^s(t)` is `f^s(x₀)`, and that of a term the
  variable `x₀`. Each item is an instance of its head label, and substitution keeps head labels
  (`Item.headLabel_subst`), so the variants of lists are variants of the lists labelled by heads
  (`variant_byHeads`). `headEmbed c` labels each item of the lists `c i` by its head label and
  requires every literal.
* **Relabelling by heads** (`gradedWeightedExecution_union_headEmbed`). Under completeness on all
  symbols, a programme `P` that requires every literal and whose values are literals has, beside
  any `W`, the coefficients of `headEmbed` of its values: the labels of a literal value play no
  part there.
* **The pattern of a class** (`patternOf`, `residualSeries_eq_tsum_patternOf`). A class of `X^cp`
  on `H` goes to its degree with the configuration of the values of its residual; the residual
  series at a pattern is the sum of the weights over the classes sent to it.
* **The weights through patterns** (`gradedWeightedExecution_union_patterns`). Staging
  (`gradedWeightedExecution_union_hide_or`) gives the coefficients of `W + Z`; relabelling by
  heads those of `W + Z` with head labels; merging the classes into their patterns
  (`gradedWeightedExecution_union_merge_of_variant`, along `patternOf`) those of `W + Pat` with
  head labels and the weights `u_Z`; and relabelling back those of `W + Pat_{u_Z}`.

Readings of the paper's statements:
* The coefficients and the programmes are read as in `Patterns.lean`: programmes whose groups are
  trivial, `W` with any weights and degrees, the indices of `X` and `W` in the universe of the
  symbols, and coefficients at labelled clauses up to variants that keep the labels. The degrees
  of `X` are at least `1`, as Paper I's degrees are; no bound on the degrees of `W` is needed.
* The paper passes through `Z^v` (Lemma A.13) and merges the lists of `Z^v` into those of
  `Pat_{u_Z}` (Theorem 6.9(2)) along renamings of `Rc`, which rename each label on its own. The
  merging in Lean (Lemma A.11, `Transport.lean`) moves links along renamings that keep the
  labels, and two lists labelled by themselves have one only when their values agree up to
  order. Labelling every value by its head instead, which every renaming keeps, replaces the
  paper's renaming of labels for this step; under completeness on all symbols the labels of
  literal values play no part (Lemma A.13, `gradedWeightedExecution_requireAll_eq`), so the
  relabelling keeps every coefficient.
* Lemma 3.20, which the paper cites to present `X^cp_H` skeletally, is not needed: the hiding has
  one index for each class. The indices of weight `0` that `Pat_{u_Z}` adds need no step: the sum
  over the classes sent to a pattern that no class reaches is `0`.

Core declarations used: `Item`, `Item.literal`, `Item.subst`, `Term`, `LabelledItem`,
`LabelledItem.ext`, `LabelledItem.instantiate`, `LabelledClause`, `LabelledClause.values`,
`LabelledClause.labels`, `LabelledClause.instantiate`, `LabelledClause.InstanceOf`,
`LabelledClause.Variant`, `Clause`, `Clause.subst`, `Clause.InstanceOf`, `Clause.Variant`,
`Programme`, `Programme.requirement`, `Programme.union`, `Programme.values`, `Programme.labels`,
`Programme.union_values`, `Programme.union_labels`, `Programme.Avoids`, `Programme.hide`,
`ProgrammeExecution`, `ProgrammeExecution.rep_accepted`, `Interaction.Admissible.nonempty`. Package
declarations used: `requireAll`, `gradedWeightedExecution`, `gradedWeightedExecution_requireAll_eq`,
`gradedWeightedExecution_union_hide_or`, `gradedWeightedExecution_union_merge_of_variant`,
`classDegree`, `interactionDegree`, `hiddenWeight`, `Configuration.mk`, `clauseVariant_out_mk`, and
from `Patterns.lean` `requireAll_eq_self`, `ListOfLiterals`, `LiteralValues`, `Pattern`,
`Pattern.ext_iff`, `Pattern.degree`, `Pattern.clause`, `Pattern.listOfLiterals_clause`,
`Pattern.programme`, `Pattern.values_programme`, `residualSeries`.
-/

namespace Contraction

open TranscendentalSyntax
open scoped ENNReal

universe u

variable {Symbol : Type u}

/-! ## Head labels -/

namespace Item

/-- The *head label* of an item: `f^s(x₀)` for a literal `f^s(t)`, and the variable `x₀` for a
term. -/
def headLabel : Item Symbol → Item Symbol
  | .term _ => .term (.var 0)
  | .literal a => .literal ⟨a.sign, a.symbol, .var 0⟩

/-- Substitution keeps head labels. -/
@[simp] theorem headLabel_subst (ρ : ℕ → Term Symbol) (x : Item Symbol) :
    headLabel (x.subst ρ) = headLabel x := by
  cases x <;> rfl

end Item

/-- An item labelled by its head label, of which it is an instance. -/
def LabelledItem.byHead (x : Item Symbol) : LabelledItem Symbol where
  value := x
  label := Item.headLabel x
  isInstance := by
    cases x with
    | term t => exact ⟨fun _ => t, rfl⟩
    | literal a => exact ⟨fun _ => a.arg, rfl⟩

/-- A list with each item labelled by its head label. -/
def LabelledClause.byHeads (c : Clause Symbol) : LabelledClause Symbol :=
  c.map LabelledItem.byHead

/-- The values of a list labelled by heads are the list. -/
@[simp] theorem values_byHeads (c : Clause Symbol) : (LabelledClause.byHeads c).values = c := by
  simp [LabelledClause.byHeads, LabelledClause.values, LabelledItem.byHead, Function.comp_def]

/-- The labels of a list labelled by heads are the head labels of its items. -/
theorem labels_byHeads (c : Clause Symbol) :
    (LabelledClause.byHeads c).labels = c.map Item.headLabel := by
  simp [LabelledClause.byHeads, LabelledClause.labels, LabelledItem.byHead, Function.comp_def]

/-- Instantiating a list labelled by heads labels its instance by heads. -/
theorem instantiate_byHeads (ρ : ℕ → Term Symbol) (c : Clause Symbol) :
    (LabelledClause.byHeads c).instantiate ρ = LabelledClause.byHeads (c.subst ρ) := by
  simp only [LabelledClause.instantiate, LabelledClause.byHeads, Clause.subst, List.map_map]
  exact List.map_congr_left fun x _ => LabelledItem.ext rfl (Item.headLabel_subst ρ x).symm

/-- An instance of a list is an instance of it once both are labelled by heads. -/
theorem instanceOf_byHeads {c c' : Clause Symbol} (h : Clause.InstanceOf c c') :
    LabelledClause.InstanceOf (LabelledClause.byHeads c) (LabelledClause.byHeads c') := by
  obtain ⟨ρ, hρ⟩ := h
  exact ⟨ρ, by rw [instantiate_byHeads]; exact hρ.map LabelledItem.byHead⟩

/-- **Variants of lists are variants once labelled by heads**: a variant renames the values and
keeps their heads, so it keeps the head labels. -/
theorem variant_byHeads {c c' : Clause Symbol} (h : Clause.Variant c c') :
    LabelledClause.Variant (LabelledClause.byHeads c) (LabelledClause.byHeads c') :=
  ⟨instanceOf_byHeads h.1, instanceOf_byHeads h.2⟩

section HeadEmbed

variable {ι κ : Type u}

/-- The programme of the lists `c i`, each item labelled by its head label, with every literal
required. -/
def headEmbed (c : ι → Clause Symbol) : Programme ι Symbol where
  clauses i := LabelledClause.byHeads (c i)
  requirement _ := True
  closedUnderRenaming _ _ _ h := h
  representationInvariant _ _ _ := trivial

/-- The values of `headEmbed c` are the lists `c i`. -/
theorem values_headEmbed (c : ι → Clause Symbol) (i : ι) : (headEmbed c).values i = c i :=
  values_byHeads (c i)

/-- The labels of `headEmbed c` are the head labels of the items of the lists `c i`. -/
theorem labels_headEmbed (c : ι → Clause Symbol) (i : ι) :
    (headEmbed c).labels i = (c i).map Item.headLabel :=
  labels_byHeads (c i)

variable [DecidableEq Symbol] {W : Programme κ Symbol}

/-- **Relabelling by heads**: let `P` require every literal and have as values lists of literals
`c i`. Under completeness on all symbols, `W + P` and `W + headEmbed c` have the same
coefficients, for all weights and degrees: they have the same values, and their labels differ
only at literal values. -/
theorem gradedWeightedExecution_union_headEmbed {P : Programme ι Symbol} {c : ι → Clause Symbol}
    (hc : ∀ i, P.values i = c i) (hP : ∀ i, ListOfLiterals (c i))
    (hreq : ∀ a, P.requirement a) (w : κ ⊕ ι → ℝ≥0∞) (deg : κ ⊕ ι → ℕ) (n : ℕ)
    (R : LabelledClause Symbol) :
    gradedWeightedExecution (W.union P) w deg (fun _ => True) n R =
      gradedWeightedExecution (W.union (headEmbed c)) w deg (fun _ => True) n R := by
  have hv : ∀ x, (W.union P).values x = (W.union (headEmbed c)).values x := by
    rintro (a | i)
    · rfl
    · rw [Programme.union_values, Programme.union_values, Sum.elim_inr, Sum.elim_inr, hc,
        values_headEmbed]
  have hl : ∀ x (k : ℕ), ((W.union P).labels x)[k]? ≠ ((W.union (headEmbed c)).labels x)[k]? →
      ∃ a, ((W.union P).values x)[k]? = some (Item.literal a) := by
    rintro (a | i) k hne
    · exact absurd rfl hne
    · rw [Programme.union_values, Sum.elim_inr, hc]
      cases hx : (c i)[k]? with
      | none =>
        refine absurd ?_ hne
        have hP' : (P.values i)[k]? = none := by rw [hc, hx]
        simp only [Programme.values, LabelledClause.values, List.getElem?_map,
          Option.map_eq_none_iff] at hP'
        rw [Programme.union_labels, Programme.union_labels, Sum.elim_inr, Sum.elim_inr,
          labels_headEmbed, List.getElem?_map, hx, Option.map_none]
        simp only [Programme.labels, LabelledClause.labels, List.getElem?_map, hP',
          Option.map_none]
      | some x =>
        obtain ⟨a, rfl⟩ := hP i x (List.mem_of_getElem? hx)
        exact ⟨a, rfl⟩
  rw [← requireAll_eq_self (X := W.union P) fun a => Or.inr (hreq a),
    ← requireAll_eq_self (X := W.union (headEmbed c)) fun _ => Or.inr trivial]
  exact gradedWeightedExecution_requireAll_eq hv hl w deg n R

end HeadEmbed

/-! ## The pattern of a class -/

section Patterns

variable [DecidableEq Symbol] {ι κ : Type u} {X : Programme ι Symbol} {H : Symbol → Prop}
  {nX : ι → ℕ}

omit [DecidableEq Symbol] in
/-- With every degree at least `1`, a class has degree at least `1`: its representative has an
instance. -/
theorem one_le_classDegree {A : Symbol → Prop} (hX : ∀ i, 1 ≤ nX i)
    (c : ProgrammeExecution X A) : 1 ≤ classDegree X A nX c := by
  obtain ⟨i, l, hl⟩ :=
    List.exists_cons_of_ne_nil (ProgrammeExecution.rep_accepted X A c).admissible.nonempty
  rw [classDegree, interactionDegree, hl, List.map_cons, List.sum_cons]
  have := hX i
  omega

/-- **The pattern of a class** of `X^cp` on `H`: its degree, with the configuration of the values
of its residual. -/
noncomputable def patternOf (hX : ∀ i, 1 ≤ nX i) (hZ : LiteralValues X H)
    (c : ProgrammeExecution (requireAll X) H) : Pattern Symbol where
  degree := classDegree (requireAll X) H nX c
  config := Configuration.mk (((requireAll X).hide H).values c)
  one_le_degree := one_le_classDegree hX c
  ofLiterals := hZ c

/-- **The residual series at a pattern** is the sum of the weights of the classes whose pattern
it is. -/
theorem residualSeries_eq_tsum_patternOf (hX : ∀ i, 1 ≤ nX i) (hZ : LiteralValues X H)
    (wX : ι → ℝ≥0∞) (p : Pattern Symbol) :
    residualSeries X wX nX H p =
      ∑' c : {c // patternOf hX hZ c = p}, hiddenWeight (requireAll X) wX H c.1 := by
  let e : {c // patternOf hX hZ c = p} ≃ {c : ProgrammeExecution (requireAll X) H //
      classDegree (requireAll X) H nX c = p.degree ∧
        Configuration.mk (((requireAll X).hide H).values c) = p.config} :=
    Equiv.subtypeEquivRight fun _ => Pattern.ext_iff
  exact (e.tsum_eq fun c => hiddenWeight (requireAll X) wX H c.1).symm

/-- **The weights through patterns** (Paper I, the first step of the proof of Theorem 6.20): let
`W` be free of `H`, every degree of `X` at least `1`, and the values of the residual programme
`Z` literals. Then `(X + W)^cp` and `(Pat_{u_Z} + W)^cp`, written with `W` first, have the same
coefficient at every degree `n` and labelled clause `R`, on all symbols. -/
theorem gradedWeightedExecution_union_patterns {W : Programme κ Symbol} (hW : W.Avoids H)
    (hX : ∀ i, 1 ≤ nX i) (hZ : LiteralValues X H) (wX : ι → ℝ≥0∞) (wW : κ → ℝ≥0∞)
    (nW : κ → ℕ) (n : ℕ) (R : LabelledClause Symbol) :
    gradedWeightedExecution (W.union (requireAll X)) (Sum.elim wW wX) (Sum.elim nW nX)
        (fun _ => True) n R =
      gradedWeightedExecution (W.union (Pattern.programme Symbol))
        (Sum.elim wW (residualSeries X wX nX H)) (Sum.elim nW Pattern.degree)
        (fun _ => True) n R := by
  have e₁ := gradedWeightedExecution_union_hide_or (X := requireAll X) (B := fun _ => True) hW
    wX wW nX nW n R
  simp only [or_true] at e₁
  have e₂ := gradedWeightedExecution_union_headEmbed (W := W) (P := (requireAll X).hide H)
    (c := ((requireAll X).hide H).values) (fun _ => rfl) hZ (fun _ => trivial)
    (Sum.elim wW (hiddenWeight (requireAll X) wX H))
    (Sum.elim nW (classDegree (requireAll X) H nX)) n R
  have e₃ := gradedWeightedExecution_union_merge_of_variant (W := W)
    (Z := headEmbed ((requireAll X).hide H).values) (Q := headEmbed Pattern.clause)
    (k := patternOf hX hZ) (fun _ => Iff.rfl) (fun _ => variant_byHeads (clauseVariant_out_mk _))
    (wW := wW) (residualSeries_eq_tsum_patternOf hX hZ wX) (nW := nW)
    (nZ := classDegree (requireAll X) H nX) (nQ := Pattern.degree) (fun _ => rfl)
    (fun _ => True) n R
  have e₄ := gradedWeightedExecution_union_headEmbed (W := W) (P := Pattern.programme Symbol)
    (c := Pattern.clause) (congrFun Pattern.values_programme) Pattern.listOfLiterals_clause
    (fun _ => trivial) (Sum.elim wW (residualSeries X wX nX H)) (Sum.elim nW Pattern.degree) n R
  exact e₁.symm.trans (e₂.trans (e₃.trans e₄.symm))

end Patterns

end Contraction
