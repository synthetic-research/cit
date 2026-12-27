import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.ProbeRealisation

/-!
# Full abstraction for weights

Paper I (Structure) at main 2318641a, Theorem 6.20 (STR-120), *Full abstraction for weights*,
(1) for programmes whose groups are trivial: `X ≃^{H,cp}_μ Y` if and only if `û_Z = û_V`
(`configurationWeightsEquivCp_iff_transform_eq`); the theorem's last sentence, that plain
contexts suffice, in a stronger form (`configurationWeightsEquivCp_of_probes`); and
Corollary 6.21 (STR-121), *One-sided values*, for the same programmes
(`configurationWeightsEquivCp_iff_residualSeries_eq`). The "if" of (1) is
`configurationWeightsEquivCp_of_transform_eq`; this module proves the "only if", with the
realisation by probes. The items are labelled F1 to F6, as in the plan of the proof.

* **Patterns with a literal on `H`** (F1; `transform_residualSeries_eq_zero`): `û_Z(p) = 0` when
  the list of `p` has a literal on `H`, for every programme `X`. No value of `Z` has a literal on
  `H` (`not_mem_values_hide_requireAll`): such a literal sits at an unlinked occurrence, whose
  label is on `H` and required under completeness, so linked. So `u_Z(p) = 0`
  (`residualSeries_eq_zero_of_mem`), and a derivation of `p` has an instance of a pattern with a
  literal on `H`, of weight `0` (`groupoidWeight_derivation_eq_zero_of_mem`).
* **The probe's coefficient** (`configurationGradedWeightedExecution_probe_requireAll`): for a
  pattern `p = (n, K)` with no literal on `H`, the coefficient of `(X + W_K)^cp` at
  `z^{n+k} M(K)`, with caps of weight `1` and degree `1`, is `û_Z(p)`: the weights through
  patterns, then the realisation by probes.
* **The "only if"** (F2; `transform_eq_of_probes`, `transform_eq_of_configurationWeightsEquivCp`):
  if `X` and `Y` agree at the probes' coefficients (`AgreeAtProbes`), and in particular if
  `X ≃^{H,cp}_μ Y`, then `û_Z = û_V`: at patterns with no literal on `H` by the probe's
  coefficient, at the others by F1.
* **Plain contexts suffice** (F5; `configurationWeightsEquivCp_of_probes`,
  `configurationWeightsEquivCp_iff_agreeAtProbes`): agreement at the probes' coefficients alone
  gives `X ≃^{H,cp}_μ Y`, through the "if" of (1).
* **Theorem 6.20(1)** (F3; `configurationWeightsEquivCp_iff_transform_eq`, and in the finer form
  `weightsEquivCp_iff_transform_eq`).
* **The finer relation is the relation** (F4; `weightsEquivCp_iff_configurationWeightsEquivCp`):
  under the hypotheses of the theorem, `WeightsEquivCp`, at labelled lists up to variants that
  keep the labels, holds exactly when `ConfigurationWeightsEquivCp` does, as both say
  `û_Z = û_V`.
* **One-sided values** (F6; `NoComplementaryValues`,
  `transform_residualSeries_of_noComplementaryValues`,
  `configurationWeightsEquivCp_iff_residualSeries_eq`): when no two literals of the values of `Z`
  are complementary, no derivation has a positive weight over `Pat_{u_Z}`
  (`groupoidWeight_derivation_eq_zero_of_noComplementaryValues`). A link of a derivation joins
  complementary literals of two of its instances, and if both patterns had positive weight,
  these literals would be renamings of literals of values of `Z`
  (`exists_literal_of_residualSeries_ne_zero`), complementary too. So `û_Z = u_Z`, and
  Theorem 6.20(1) gives the corollary.

Readings of the paper's statements:
* The hypotheses are those of the "if" of (1): the values of `Z` and `V` literals
  (`LiteralValues`) and the degrees of `X` and `Y` at least `1`, as Paper I's programmes have. No
  finiteness is used. F1 needs no hypothesis.
* "Plain contexts suffice: the empty programme, and one plain programme `W_K` for each nonempty
  configuration `K` of literals not on `H`" is read as F5. The probe of a pattern is that of its
  list, a fixed list of its configuration, so there is one probe for each configuration. The
  probe of the empty list has no clause: it is the empty programme up to the type of its indices.
  F5 is stronger than the sentence, since it needs agreement only at the probes' coefficients
  `z^{n+k} M(K)`, not at every coefficient.
* In Corollary 6.21, "no two of the values of `Z` complementary" is `NoComplementaryValues`: no
  literal of a value of `Z` is complementary (`Literal.Complementary`) to a literal of a value of
  `Z`, the same value included. `μ(Z^v) = μ(V^v)` is read as `u_Z = u_V`: the residual series is
  the weight series of `Z` with labels forgotten, the reason Theorem 6.20 gives.

Core declarations used: `Programme`, `Programme.hide`, `Programme.values`, `Programme.union`,
`Programme.Required`, `Programme.Accepted.complete`, `Programme.literal_labels_of_values`,
`ProgrammeExecution`, `ProgrammeExecution.rep`, `ProgrammeExecution.rep_accepted`,
`ProgrammeExecution.residual_values`, `Execution`, `Execution.rep_accepted`, `Execution.resolvent`,
`Interaction.Accepted.admissible`, `Interaction.Admissible`, `Interaction.Admissible.complementary`,
`Interaction.resolvent`, `Interaction.mem_unlinked`, `Interaction.item_eq_some`,
`Interaction.literal_eq_some`, `Item.rename`, `Item.subst`, `Literal`, `Literal.subst`,
`Literal.Complementary`, `Literal.Complementary.of_subst`. Package declarations used: `requireAll`,
`groupoidWeight`, `classDegree`, `configurationGradedWeightedExecution`,
`LabelledClause.configuration`, `Configuration.mk`, `Configuration.mk_eq_mk`,
`Configuration.mk_out`, `Item.head`, `listHeads`, `listHeads_of_variant`,
`AtOne.exists_unlinked_of_mem_resolvent`, from `Patterns.lean` `LiteralValues`, `WeightsEquivCp`,
`Pattern`, `Pattern.clause`, `Pattern.config`, `Pattern.degree`, `residualSeries`,
`Pattern.Derivation`, `Pattern.Derivation.interaction`, `Pattern.Derivation.sources`,
`Pattern.Derivation.groupoidWeight_eq_coef_mul`, `Pattern.transform`, from
`LabelledConfigurations.lean` `ConfigurationWeightsEquivCp`, `WeightsEquivCp.configuration`,
`configurationGradedWeightedExecution_union_patterns`, from `TransformWeights.lean`
`weightsEquivCp_of_transform_eq`, `configurationWeightsEquivCp_of_transform_eq`, from `Probes.lean`
`probe`, `probe_avoids`, `markerClause`, `mem_listHeads`, and from `ProbeRealisation.lean`
`configurationGradedWeightedExecution_probe`. Constructors, generated lemmas, and the fields of
terms, literals, items, occurrences, interactions and labelled items and expressions are not listed.
-/

namespace Contraction

open TranscendentalSyntax
open scoped ENNReal

universe u

variable {Symbol : Type u} [DecidableEq Symbol]

/-! ## Patterns with a literal on `H` -/

section LiteralsOnH

variable {ι : Type u} (X : Programme ι Symbol) (wX : ι → ℝ≥0∞) (nX : ι → ℕ)
  (H : Symbol → Prop)

/-- **No value of `Z` has a literal on `H`** (Paper I, the proof of Theorem 6.20): a literal of a
value of the hiding of `X^cp` on `H` sits at an unlinked occurrence of the representative, and
its label, on `H` and required under completeness, would be linked. -/
theorem not_mem_values_hide_requireAll (c : ProgrammeExecution (requireAll X) H)
    {a : Literal Symbol} (ha : Item.literal a ∈ ((requireAll X).hide H).values c) :
    ¬ H a.symbol := by
  intro hH
  have hv : ((requireAll X).hide H).values c =
      (ProgrammeExecution.rep (requireAll X) H c).resolvent (requireAll X).values :=
    ProgrammeExecution.residual_values (requireAll X) H c
  rw [hv] at ha
  obtain ⟨o, ho, x, hx, hxa⟩ := AtOne.exists_unlinked_of_mem_resolvent ha
  cases x with
  | term t => simp [Item.head] at hxa
  | literal b =>
    simp only [Item.head, Option.some.injEq, Prod.mk.injEq] at hxa
    have hb : H b.symbol := by rw [← hxa.2]; exact hH
    obtain ⟨b', σ, hb', rfl⟩ :=
      Programme.literal_labels_of_values (Interaction.literal_eq_some.2 hx)
    exact (Interaction.mem_unlinked.1 ho).2
      ((ProgrammeExecution.rep_accepted (requireAll X) H c).complete o b' hb' ⟨hb, trivial⟩)

/-- A class of `X^cp` on `H` whose residual has values of the configuration of `q` exists when
`u_Z(q) ≠ 0`. -/
theorem exists_of_residualSeries_ne_zero {q : Pattern Symbol}
    (h : residualSeries X wX nX H q ≠ 0) :
    ∃ c, Configuration.mk (((requireAll X).hide H).values c) = q.config := by
  by_contra hc
  push Not at hc
  refine h ?_
  rw [residualSeries]
  have : IsEmpty {c : ProgrammeExecution (requireAll X) H //
      classDegree (requireAll X) H nX c = q.degree ∧
        Configuration.mk (((requireAll X).hide H).values c) = q.config} :=
    ⟨fun c => hc c.1 c.2.2⟩
  exact tsum_empty

/-- **The literals of a pattern of positive value** (Paper I, the proof of Theorem 6.20): when
`u_Z(q) ≠ 0`, each literal of the list of `q` is a renaming of a literal of a value of `Z`. -/
theorem exists_literal_of_residualSeries_ne_zero {q : Pattern Symbol}
    (h : residualSeries X wX nX H q ≠ 0) {a : Literal Symbol} (ha : Item.literal a ∈ q.clause) :
    ∃ c b, ∃ σ : ℕ → Term Symbol,
      Item.literal b ∈ ((requireAll X).hide H).values c ∧ b.subst σ = a := by
  obtain ⟨c, hc⟩ := exists_of_residualSeries_ne_zero X wX nX H h
  obtain ⟨π, hπ⟩ := Configuration.mk_eq_mk.1 (hc.trans (Configuration.mk_out q.config).symm)
  obtain ⟨x, hx, hxa⟩ := List.mem_map.1 (hπ.symm.subset ha)
  cases x with
  | term t => simp [Item.rename, Item.subst] at hxa
  | literal b =>
    simp only [Item.rename, Item.subst, Item.literal.injEq] at hxa
    exact ⟨c, b, _, hx, hxa⟩

/-- **`u_Z(p) = 0` at a pattern with a literal on `H`** (Paper I, the proof of Theorem 6.20): no
value of `Z` has one. -/
theorem residualSeries_eq_zero_of_mem {p : Pattern Symbol} {a : Literal Symbol}
    (ha : Item.literal a ∈ p.clause) (hH : H a.symbol) : residualSeries X wX nX H p = 0 := by
  by_contra h
  obtain ⟨c, b, σ, hb, rfl⟩ := exists_literal_of_residualSeries_ne_zero X wX nX H h ha
  exact not_mem_values_hide_requireAll X H c hb hH

/-- **A derivation of a pattern with a literal on `H` weighs `0`** over `Pat_{u_Z}` (Paper I, the
proof of Theorem 6.20): its plain residual has a literal on `H`, an instance of a literal of the
list of one of its instances, a pattern with a literal on `H`, of weight `0`. -/
theorem groupoidWeight_derivation_eq_zero_of_mem {p : Pattern Symbol} {a : Literal Symbol}
    (ha : Item.literal a ∈ p.clause) (hH : H a.symbol) (d : p.Derivation) :
    groupoidWeight (residualSeries X wX nX H) d.interaction = 0 := by
  rw [Pattern.Derivation.groupoidWeight_eq_coef_mul]
  -- the head of `a` is a head of the plain residual, whose configuration is that of `p`
  have hmem : (a.sign, a.symbol) ∈ listHeads (Execution.resolvent _ _ _ d.1) := by
    rw [listHeads_of_variant
      (Configuration.mk_eq_mk.1 (d.2.2.2.trans (Configuration.mk_out p.config).symm))]
    exact mem_listHeads.2 ⟨a, ha, rfl⟩
  obtain ⟨y, hy, hya⟩ : ∃ y ∈ Execution.resolvent _ _ _ d.1,
      Item.head y = some (a.sign, a.symbol) := hmem
  obtain ⟨o, -, x, hx, hyx⟩ := AtOne.exists_unlinked_of_mem_resolvent hy
  rw [hya] at hyx
  cases x with
  | term t => simp [Item.head] at hyx
  | literal b =>
    simp only [Item.head, Option.some.injEq, Prod.mk.injEq] at hyx
    obtain ⟨q, hq, hqb⟩ := Interaction.item_eq_some.1 hx
    have h0 : (d.sources.map (residualSeries X wX nX H)).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨q, Multiset.mem_coe.2 (List.mem_of_getElem? hq),
        residualSeries_eq_zero_of_mem X wX nX H (List.mem_of_getElem? hqb)
          (by rw [← hyx.2]; exact hH)⟩)
    rw [h0, mul_zero]

/-- **`û_Z(p) = 0` at a pattern with a literal on `H`** (F1; Paper I, the proof of Theorem 6.20,
the converse): `u_Z(p) = 0`, and every derivation of `p` weighs `0`. This holds for every
programme `X`. -/
theorem transform_residualSeries_eq_zero {p : Pattern Symbol} {a : Literal Symbol}
    (ha : Item.literal a ∈ p.clause) (hH : H a.symbol) :
    Pattern.transform (residualSeries X wX nX H) p = 0 := by
  have h0 : ∑' d : p.Derivation, groupoidWeight (residualSeries X wX nX H) d.interaction = 0 := by
    simp only [groupoidWeight_derivation_eq_zero_of_mem X wX nX H ha hH, tsum_zero]
  rw [Pattern.transform, residualSeries_eq_zero_of_mem X wX nX H ha hH, h0, zero_add]

end LiteralsOnH

/-! ## The "only if" and plain contexts -/

section OnlyIf

variable {ι ι' : Type u}

/-- **Agreement at the probes** (Paper I, Theorem 6.20, its last sentence): for every pattern
`(n, K)` with no literal on `H`, `(X + W_K)^cp` and `(Y + W_K)^cp`, with caps of weight `1` and
degree `1`, have the same coefficient at `z^{n+k} M(K)`. -/
def AgreeAtProbes (X : Programme ι Symbol) (wX : ι → ℝ≥0∞) (nX : ι → ℕ)
    (Y : Programme ι' Symbol) (wY : ι' → ℝ≥0∞) (nY : ι' → ℕ) (H : Symbol → Prop) : Prop :=
  ∀ p : Pattern Symbol, (∀ a : Literal Symbol, Item.literal a ∈ p.clause → ¬ H a.symbol) →
    configurationGradedWeightedExecution ((probe p.clause).union (requireAll X))
        (Sum.elim (fun _ => 1) wX) (Sum.elim (fun _ => 1) nX) (fun _ => True)
        (p.degree + p.clause.length) (LabelledClause.configuration (markerClause p.clause)) =
      configurationGradedWeightedExecution ((probe p.clause).union (requireAll Y))
        (Sum.elim (fun _ => 1) wY) (Sum.elim (fun _ => 1) nY) (fun _ => True)
        (p.degree + p.clause.length) (LabelledClause.configuration (markerClause p.clause))

variable {X : Programme ι Symbol} {Y : Programme ι' Symbol} {wX : ι → ℝ≥0∞} {nX : ι → ℕ}
  {wY : ι' → ℝ≥0∞} {nY : ι' → ℕ} {H : Symbol → Prop}

/-- **The probe's coefficient** (Paper I, the proof of Theorem 6.20, the realisation): let the
degrees of `X` be at least `1` and the values of `Z` literals. For a pattern `p = (n, K)` with no
literal on `H`, the coefficient of `(X + W_K)^cp`, with caps of weight `1` and degree `1`, at
`z^{n+k} M(K)` is `û_Z(p)`. -/
theorem configurationGradedWeightedExecution_probe_requireAll (hX : ∀ i, 1 ≤ nX i)
    (hZ : LiteralValues X H) {p : Pattern Symbol}
    (hp : ∀ a : Literal Symbol, Item.literal a ∈ p.clause → ¬ H a.symbol) :
    configurationGradedWeightedExecution ((probe p.clause).union (requireAll X))
        (Sum.elim (fun _ => 1) wX) (Sum.elim (fun _ => 1) nX) (fun _ => True)
        (p.degree + p.clause.length) (LabelledClause.configuration (markerClause p.clause)) =
      Pattern.transform (residualSeries X wX nX H) p := by
  rw [configurationGradedWeightedExecution_union_patterns (probe_avoids hp) hX hZ]
  exact configurationGradedWeightedExecution_probe _ p

/-- `X ≃^{H,cp}_μ Y` gives agreement at the probes, which are free of `H`, with degrees `1`. -/
theorem ConfigurationWeightsEquivCp.agreeAtProbes
    (h : ConfigurationWeightsEquivCp X wX nX Y wY nY H) : AgreeAtProbes X wX nX Y wY nY H :=
  fun p hp => h _ (probe p.clause) (probe_avoids hp) (fun _ => 1) (fun _ => 1) (fun _ => le_rfl)
    _ _

/-- **The transforms from the probes** (F2; Paper I, the proof of Theorem 6.20, the converse): let
the values of `Z` and `V` be literals and every degree of `X` and `Y` at least `1`. If `X` and
`Y` agree at the probes, then `û_Z = û_V`. -/
theorem transform_eq_of_probes (hX : ∀ i, 1 ≤ nX i) (hY : ∀ i, 1 ≤ nY i)
    (hZ : LiteralValues X H) (hV : LiteralValues Y H) (h : AgreeAtProbes X wX nX Y wY nY H) :
    Pattern.transform (residualSeries X wX nX H) =
      Pattern.transform (residualSeries Y wY nY H) := by
  funext p
  by_cases hp : ∃ a : Literal Symbol, Item.literal a ∈ p.clause ∧ H a.symbol
  · obtain ⟨a, ha, hH⟩ := hp
    rw [transform_residualSeries_eq_zero X wX nX H ha hH,
      transform_residualSeries_eq_zero Y wY nY H ha hH]
  · push Not at hp
    rw [← configurationGradedWeightedExecution_probe_requireAll hX hZ hp,
      ← configurationGradedWeightedExecution_probe_requireAll hY hV hp]
    exact h p hp

/-- **The "only if" of Theorem 6.20(1)** (F2; Paper I, the proof of Theorem 6.20, the converse):
let the values of `Z` and `V` be literals and every degree of `X` and `Y` at least `1`. If
`X ≃^{H,cp}_μ Y`, then `û_Z = û_V`. -/
theorem transform_eq_of_configurationWeightsEquivCp (hX : ∀ i, 1 ≤ nX i) (hY : ∀ i, 1 ≤ nY i)
    (hZ : LiteralValues X H) (hV : LiteralValues Y H)
    (h : ConfigurationWeightsEquivCp X wX nX Y wY nY H) :
    Pattern.transform (residualSeries X wX nX H) =
      Pattern.transform (residualSeries Y wY nY H) :=
  transform_eq_of_probes hX hY hZ hV h.agreeAtProbes

/-- **Plain contexts suffice** (F5; Paper I, Theorem 6.20, its last sentence), in a stronger
form: let the values of `Z` and `V` be literals and every degree of `X` and `Y` at least `1`. If
`X` and `Y` agree at the probes' coefficients, then `X ≃^{H,cp}_μ Y`. -/
theorem configurationWeightsEquivCp_of_probes (hX : ∀ i, 1 ≤ nX i) (hY : ∀ i, 1 ≤ nY i)
    (hZ : LiteralValues X H) (hV : LiteralValues Y H) (h : AgreeAtProbes X wX nX Y wY nY H) :
    ConfigurationWeightsEquivCp X wX nX Y wY nY H :=
  configurationWeightsEquivCp_of_transform_eq hX hY hZ hV (transform_eq_of_probes hX hY hZ hV h)

/-- **Plain contexts suffice, as an equivalence** (F5; Paper I, Theorem 6.20): under the
hypotheses of the theorem, `X ≃^{H,cp}_μ Y` exactly when `X` and `Y` agree at the probes'
coefficients. -/
theorem configurationWeightsEquivCp_iff_agreeAtProbes (hX : ∀ i, 1 ≤ nX i)
    (hY : ∀ i, 1 ≤ nY i) (hZ : LiteralValues X H) (hV : LiteralValues Y H) :
    ConfigurationWeightsEquivCp X wX nX Y wY nY H ↔ AgreeAtProbes X wX nX Y wY nY H :=
  ⟨ConfigurationWeightsEquivCp.agreeAtProbes, configurationWeightsEquivCp_of_probes hX hY hZ hV⟩

/-- **Full abstraction for weights** (F3; Paper I, Theorem 6.20(1)), for programmes whose groups
are trivial: let the values of `Z` and `V` be literals and every degree of `X` and `Y` at least
`1`. Then `X ≃^{H,cp}_μ Y` if and only if `û_Z = û_V`. -/
theorem configurationWeightsEquivCp_iff_transform_eq (hX : ∀ i, 1 ≤ nX i)
    (hY : ∀ i, 1 ≤ nY i) (hZ : LiteralValues X H) (hV : LiteralValues Y H) :
    ConfigurationWeightsEquivCp X wX nX Y wY nY H ↔
      Pattern.transform (residualSeries X wX nX H) =
        Pattern.transform (residualSeries Y wY nY H) :=
  ⟨transform_eq_of_configurationWeightsEquivCp hX hY hZ hV,
    configurationWeightsEquivCp_of_transform_eq hX hY hZ hV⟩

/-- **Full abstraction for weights, at labelled lists** (F3; Paper I, Theorem 6.20(1), in the finer
form): under the same hypotheses, `(X + W)^cp` and `(Y + W)^cp` have the same coefficients at
every labelled list, up to variants that keep the labels, for every `W` free of `H` with any
weights and degrees, if and only if `û_Z = û_V`. -/
theorem weightsEquivCp_iff_transform_eq (hX : ∀ i, 1 ≤ nX i) (hY : ∀ i, 1 ≤ nY i)
    (hZ : LiteralValues X H) (hV : LiteralValues Y H) :
    WeightsEquivCp X wX nX Y wY nY H ↔
      Pattern.transform (residualSeries X wX nX H) =
        Pattern.transform (residualSeries Y wY nY H) :=
  ⟨fun h => transform_eq_of_configurationWeightsEquivCp hX hY hZ hV h.configuration,
    weightsEquivCp_of_transform_eq hX hY hZ hV⟩

/-- **The finer relation is the relation** (F4; Paper I, Theorem 6.20): under the hypotheses of
the theorem, agreement at labelled lists up to variants that keep the labels, for contexts of
any degree, holds exactly when `X ≃^{H,cp}_μ Y` does, as both say `û_Z = û_V`. -/
theorem weightsEquivCp_iff_configurationWeightsEquivCp (hX : ∀ i, 1 ≤ nX i)
    (hY : ∀ i, 1 ≤ nY i) (hZ : LiteralValues X H) (hV : LiteralValues Y H) :
    WeightsEquivCp X wX nX Y wY nY H ↔ ConfigurationWeightsEquivCp X wX nX Y wY nY H :=
  (weightsEquivCp_iff_transform_eq hX hY hZ hV).trans
    (configurationWeightsEquivCp_iff_transform_eq hX hY hZ hV).symm

end OnlyIf

/-! ## One-sided values -/

section OneSided

variable {ι ι' : Type u}

/-- **No two values complementary** (Paper I, Corollary 6.21): no literal of a value of `Z`, the
hiding of `X^cp` on `H`, is complementary to a literal of a value of `Z`, the same value
included. -/
def NoComplementaryValues (X : Programme ι Symbol) (H : Symbol → Prop) : Prop :=
  ∀ (c c' : ProgrammeExecution (requireAll X) H) (a b : Literal Symbol),
    Item.literal a ∈ ((requireAll X).hide H).values c →
      Item.literal b ∈ ((requireAll X).hide H).values c' → ¬ a.Complementary b

variable {X : Programme ι Symbol} {Y : Programme ι' Symbol} {wX : ι → ℝ≥0∞} {nX : ι → ℕ}
  {wY : ι' → ℝ≥0∞} {nY : ι' → ℕ} {H : Symbol → Prop}

/-- **No derivation weighs** over `Pat_{u_Z}` when no two values of `Z` are complementary
(Paper I, the proof of Corollary 6.21): a link of a derivation joins complementary literals of
two of its instances. If both patterns had positive weight, these literals would be renamings of
literals of values of `Z`, which would be complementary. -/
theorem groupoidWeight_derivation_eq_zero_of_noComplementaryValues
    (hc : NoComplementaryValues X H) {p : Pattern Symbol} (d : p.Derivation) :
    groupoidWeight (residualSeries X wX nX H) d.interaction = 0 := by
  rw [Pattern.Derivation.groupoidWeight_eq_coef_mul]
  have hzero : ∀ r ∈ d.interaction.instances, residualSeries X wX nX H r = 0 →
      (d.sources.map (residualSeries X wX nX H)).prod = 0 := fun r hr h0 =>
    Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨r, Multiset.mem_coe.2 hr, h0⟩)
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ d.2.1
  obtain ⟨a, b, ha, hb, -, hab⟩ :=
    (Execution.rep_accepted _ _ _ d.1).admissible.complementary l hl
  obtain ⟨q, hq, hqa⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ha)
  obtain ⟨q', hq', hqb⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hb)
  by_cases h₁ : residualSeries X wX nX H q = 0
  · rw [hzero q (List.mem_of_getElem? hq) h₁, mul_zero]
  by_cases h₂ : residualSeries X wX nX H q' = 0
  · rw [hzero q' (List.mem_of_getElem? hq') h₂, mul_zero]
  obtain ⟨c, a', σ, ha', rfl⟩ :=
    exists_literal_of_residualSeries_ne_zero X wX nX H h₁ (List.mem_of_getElem? hqa)
  obtain ⟨c', b', τ, hb', rfl⟩ :=
    exists_literal_of_residualSeries_ne_zero X wX nX H h₂ (List.mem_of_getElem? hqb)
  exact absurd hab.of_subst (hc c c' a' b' ha' hb')

/-- **The transform is the series** when no two values of `Z` are complementary (Paper I, the
proof of Corollary 6.21): no derivation weighs, so `û_Z = u_Z`. -/
theorem transform_residualSeries_of_noComplementaryValues (hc : NoComplementaryValues X H) :
    Pattern.transform (residualSeries X wX nX H) = residualSeries X wX nX H := by
  funext p
  have h0 : ∑' d : p.Derivation, groupoidWeight (residualSeries X wX nX H) d.interaction = 0 := by
    simp only [groupoidWeight_derivation_eq_zero_of_noComplementaryValues hc, tsum_zero]
  rw [Pattern.transform, h0, add_zero]

/-- **One-sided values** (F6; Paper I, Corollary 6.21), for programmes whose groups are trivial:
let the values of `Z` and `V` be literals, no two of those of `Z` complementary nor two of those
of `V`, and every degree of `X` and `Y` at least `1`. Then `X ≃^{H,cp}_μ Y` if and only if
`u_Z = u_V`, the paper's `μ(Z^v) = μ(V^v)`: the residual series is the weight series of `Z` with
labels forgotten. -/
theorem configurationWeightsEquivCp_iff_residualSeries_eq (hX : ∀ i, 1 ≤ nX i)
    (hY : ∀ i, 1 ≤ nY i) (hZ : LiteralValues X H) (hV : LiteralValues Y H)
    (hZc : NoComplementaryValues X H) (hVc : NoComplementaryValues Y H) :
    ConfigurationWeightsEquivCp X wX nX Y wY nY H ↔
      residualSeries X wX nX H = residualSeries Y wY nY H := by
  rw [configurationWeightsEquivCp_iff_transform_eq hX hY hZ hV,
    transform_residualSeries_of_noComplementaryValues hZc,
    transform_residualSeries_of_noComplementaryValues hVc]

end OneSided

end Contraction
