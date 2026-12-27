import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.InnerColours
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.LabelledConfigurations
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.PartnerColouringClasses
import TranscendentalSyntaxMathlib.Lists.AtOne.Scalars

/-!
# Soundness through the inner colours

Paper I (Structure) at main 53df42cb, Theorem 6.20 (STR-120), *Full abstraction for weights*:
the "if" of (1), soundness, for programmes whose groups are trivial. Let the values of the
residual programmes `Z` and `V` of `X` and `Y` be literals, and every degree of `X` and `Y` at
least `1`. If the transforms of their residual series agree, `û_Z = û_V`, then
`X ≃^{H,cp}_μ Y` (`configurationWeightsEquivCp_of_transform_eq`), and so does the finer relation
at labelled lists (`weightsEquivCp_of_transform_eq`). The proof follows the paper's: each
coefficient of `μ((Pat_u + W)^cp_Sym)` depends on `u` only through `û`, by the identity of
Lemma A.15 (STR-255), which this module proves in a coloured form. The items are labelled T0 to
T5, as in the plan of the proof; E5 to E7 are those of
`TranscendentalSyntaxMathlib.Lists.AtOne.Prog.InnerColours`, and K4 and K5 those of
`TranscendentalSyntaxMathlib.Lists.AtOne.Prog.PartnerColouringClasses`.

* **Patterns of objects** (T0; `Pattern.Object`, `Pattern.ofObject`, `Pattern.ofPiece`,
  `Pattern.outerProgramme`): an object `C` of `Pat^*`, a class of the interactions over the lists
  of the patterns accepted on all symbols with no completion, has the pattern `q_C`, its degree
  with the configuration of its plain residual. The degree is at least `1`
  (`one_le_interactionDegree`), and the residual is a list of literals
  (`listOfLiterals_resolventWith`). A piece of `Pat#` at the inner colours has the pattern of its
  object (E5). `PatExt` has one index for each pattern, its list with every literal coloured
  outer, labelled by heads, and every literal required.
* **The fibres** (T1; `Pattern.transform_eq_tsum_ofPiece`): the pieces with the pattern `p` weigh
  `û(p)` in all. An object without a link is a single instance
  (`AtOne.eq_single_of_links_eq_nil`), and the single instance of `p`, with the weight `u(p)`, is
  the one with the pattern `p` (`Pattern.rep_singleObject`,
  `Pattern.eq_singleObject_of_links_eq_nil`); the objects with a link and the pattern `p` are the
  derivations of `p`.
* **The identity of Lemma A.15 in coloured form** (T2; `gradedWeightedExecution_union_transform`):
  for every programme `W` and function `u` on patterns, the coefficients of `(Pat_u + W)^cp_Sym`
  at a labelled list `R` are those of `W# + PatExt_û` on all colours at `R` read over the
  colours. The steps: colouring by partners (K5); staging at the inner colours
  (`gradedWeightedExecution_union_hide_or`, as `W#` avoids them); relabelling the pieces by heads
  (`gradedWeightedExecution_union_headEmbed`); merging the pieces along their patterns
  (`gradedWeightedExecution_union_merge_of_variant`, with T1, E6 and E7). Lemma A.15 sums over
  the sparse interactions over `Pat + W`; the interactions over `W# + PatExt` stand for them
  through the colouring, and that identification is not proved here.
* **Only through the transform** (T3; `gradedWeightedExecution_union_programme_congr`): T2 on
  both sides.
* **Soundness** (T4; `weightsEquivCp_of_transform_eq`,
  `configurationWeightsEquivCp_of_transform_eq`): the weights through patterns
  (`gradedWeightedExecution_union_patterns`) on both sides, then T3. The hypotheses are the
  paper's: literal values, and degrees at least `1`, which the weights through patterns need. No
  finiteness is used.
* **Off the residuals read over the colours** (T5;
  `PartnerColouring.gradedWeightedExecution_colour_eq_zero`): at a labelled list that is a variant
  of no `origClause R`, the coefficient of `W# + X#` is `0`, by K4.

Core declarations used: `Programme.values`, `Programme.requirement`, `Programme.union`,
`Programme.hide`, `Programme.single`, `Programme.eq_of_isomorphic_single`,
`ProgrammeExecution.rep`, `Execution`, `Execution.mk`, `Execution.mk_out`,
`Execution.mk_eq_mk_iff`, `Execution.rep`, `Execution.rep_accepted`, `Execution.isomorphic_rep`,
`Execution.resolvent`, `Interaction.Accepted`, `Interaction.Admissible.nonempty`,
`Interaction.Isomorphic`, `Interaction.Isomorphic.refl`, `Interaction.Iso.links_bwd`,
`Interaction.item_eq_some`, `Interaction.resolvent`, `Interaction.resolventWith`,
`Clause.Variant.trans`, `LabelledClause.Variant`, `LabelledClause.Variant.symm`,
`LabelledClause.Variant.trans`. Package declarations used: `interactionDegree`, `classDegree`,
`groupoidWeight`, `hiddenWeight`, `gradedWeightedExecution`,
`gradedWeightedExecution_union_hide_or`, `gradedWeightedExecution_union_merge_of_variant`,
`Configuration`, `Configuration.mk`, `Configuration.mk_out`, `mk_eq_mk_of_clauseVariant`,
`clauseVariant_out_mk`, `AtOne.accepted_single_empty`, `AtOne.resolvent_single_variant`,
`AtOne.groupoidWeight_single`, `AtOne.eq_single_of_links_eq_nil`, from `Patterns.lean`
`ListOfLiterals`, `LiteralValues`, `WeightsEquivCp`, `Configuration.ofLiterals_mk`, `Pattern`,
`Pattern.ext`, `Pattern.ext_iff`, `Pattern.degree`, `Pattern.config`, `Pattern.one_le_degree`,
`Pattern.ofLiterals`, `Pattern.clause`, `Pattern.listOfLiterals_clause`, `Pattern.programme`,
`Pattern.values_programme`, `Pattern.Derivation`, `Pattern.Derivation.interaction`,
`Pattern.transform`, `residualSeries`, from `PatternWeights.lean` `headEmbed`, `variant_byHeads`,
`gradedWeightedExecution_union_headEmbed`, `gradedWeightedExecution_union_patterns`, from
`LabelledConfigurations.lean` `ConfigurationWeightsEquivCp`, `WeightsEquivCp.configuration`, from
`PartnerColouring.lean` `Colour`, `Colour.IsInner`, `mapClause`, `InsideIndex`, `ContextIndex`,
`inside`, `context`, `context_avoids`, `decolourIndex`, from `PartnerColouringClasses.lean`
`origClause`, `residual_classEquiv`, `gradedWeightedExecution_colour`, and from
`InnerColours.lean` `innerClassEquiv`, `hiddenWeight_innerClassEquiv`,
`classDegree_innerClassEquiv`, `outerClause`, `variant_outerClause`, `values_inside_eq`,
`values_hide_inside`, `values_hide_variant_outerClause`.
-/

namespace Contraction

open TranscendentalSyntax PartnerColouring
open scoped ENNReal

universe u v

/-! ## Degrees, links and resolvents -/

section General

variable {ι : Type v}

/-- With every degree at least `1`, an interaction with an instance has degree at least `1`. -/
theorem one_le_interactionDegree {n : ι → ℕ} (hn : ∀ i, 1 ≤ n i) {δ : Interaction ι}
    (h : δ.instances ≠ []) : 1 ≤ interactionDegree n δ := by
  obtain ⟨i, l, hl⟩ := List.exists_cons_of_ne_nil h
  rw [interactionDegree, hl, List.map_cons, List.sum_cons]
  have := hn i
  omega

/-- An interaction isomorphic to one without links has no links. -/
theorem links_eq_nil_of_isomorphic {δ δ' : Interaction ι} (h : Interaction.Isomorphic δ δ')
    (hl : δ.links = []) : δ'.links = [] := by
  obtain ⟨e⟩ := h
  rw [List.eq_nil_iff_forall_not_mem]
  intro l hl'
  rcases e.links_bwd l hl' with h' | h' <;> rw [hl] at h' <;> exact List.not_mem_nil h'

variable {S : Type u}

/-- A single instance is accepted on all symbols with no completion. -/
theorem AtOne.accepted_single_all (P : ι → Clause S) (i : ι) :
    (TranscendentalSyntax.Programme.single i).Accepted P (fun _ => True) .all :=
  have h := (AtOne.accepted_single_empty P i).admissible
  ⟨⟨h.nonempty, fun _ hl => absurd hl List.not_mem_nil, h.disjoint, h.connected⟩,
    (AtOne.accepted_single_empty P i).solvable, fun _ _ _ hr => hr.elim⟩

/-- The resolvent of an interaction over lists of literals, with any substitution, is a list of
literals: its items are instances of items of the lists. -/
theorem listOfLiterals_resolventWith {P : ι → Clause S} (hP : ∀ i, ListOfLiterals (P i))
    (δ : Interaction ι) (μ : ℕ → Term S) : ListOfLiterals (δ.resolventWith P μ) := by
  intro x hx
  obtain ⟨o, -, ho⟩ := List.mem_filterMap.1 hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ho
  obtain ⟨i, -, hk⟩ := Interaction.item_eq_some.1 hy
  obtain ⟨a, rfl⟩ := hP i y (List.mem_of_getElem? hk)
  exact ⟨_, rfl⟩

/-- The resolvent of an interaction over lists of literals is a list of literals. -/
theorem listOfLiterals_resolvent [DecidableEq S] {P : ι → Clause S}
    (hP : ∀ i, ListOfLiterals (P i)) (δ : Interaction ι) : ListOfLiterals (δ.resolvent P) :=
  listOfLiterals_resolventWith hP δ _

/-- A list of literals stays one along a map of heads. -/
theorem PartnerColouring.listOfLiterals_mapClause {S' : Type v} {hd : ℕ → Sign → S → Sign × S'}
    {ψ : S → S'} {c : Clause S} (h : ListOfLiterals c) : ListOfLiterals (mapClause hd ψ c) := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 hx
  obtain ⟨a, ha⟩ := h _ (List.getElem_mem hk)
  rw [ha]
  exact ⟨_, rfl⟩

end General

/-! ## Off the residuals read over the colours -/

section Colour

variable {S : Type u} {ι κ : Type v} {W : Programme κ S} {X : Programme ι S} [DecidableEq S]

/-- **Off the residuals read over the colours** (T5): at a labelled list that is a variant of no
`origClause R`, the coefficient of `W# + X#` on all colours is `0`, for any weights and degrees.
By K4 (`residual_classEquiv`), the residual of every accepted coloured class is a variant of
one. -/
theorem PartnerColouring.gradedWeightedExecution_colour_eq_zero (hX : ∀ a, X.requirement a)
    (w : ContextIndex W ⊕ InsideIndex X → ℝ≥0∞) (deg : ContextIndex W ⊕ InsideIndex X → ℕ)
    (n : ℕ) {R' : LabelledClause (Colour S)}
    (h : ∀ R, ¬ LabelledClause.Variant R' (origClause R)) :
    gradedWeightedExecution ((context W).union (inside X)) w deg (fun _ => True) n R' = 0 :=
  tsum_eq_zero_iff.2 fun c => (h _ (c.2.1.symm.trans (residual_classEquiv hX c.1))).elim

end Colour

/-! ## Patterns of objects, and the fibres -/

namespace Pattern

variable {Symbol : Type u}

variable (Symbol) in
/-- The *objects* of `Pat^*` (Paper I, the proof of Lemma A.15): the classes of the interactions
over the lists of the patterns that are accepted on all symbols with no completion, that is
admissible on all symbols, connected and solvable. -/
abbrev Object : Type u :=
  Execution (Pattern.clause (Symbol := Symbol)) (fun _ => True) .all

variable (Symbol) in
/-- **The programme `PatExt`** (T0): one index for each pattern, its list with every literal
coloured outer, each item labelled by its head label, and every literal required. The weight `û`
and the degree of `PatExt_û` are the weights and degrees given to its indices. -/
noncomputable def outerProgramme : Programme (Pattern Symbol) (Colour Symbol) :=
  headEmbed fun p => outerClause p.clause

/-- The object of the single instance of a pattern. -/
noncomputable def singleObject (p : Pattern Symbol) : Object Symbol :=
  Execution.mk _ _ _ (TranscendentalSyntax.Programme.single p) (AtOne.accepted_single_all _ p)

variable [DecidableEq Symbol]

/-- **The pattern of an object** (T0; Paper I, the proof of Lemma A.15): `q_C`, the degree of
`C` with the configuration of its plain residual, a configuration of literals. -/
noncomputable def ofObject (d : Object Symbol) : Pattern Symbol where
  degree := interactionDegree Pattern.degree (Execution.rep _ _ _ d)
  config := Configuration.mk (Execution.resolvent _ _ _ d)
  one_le_degree := one_le_interactionDegree Pattern.one_le_degree
    (Execution.rep_accepted _ _ _ d).admissible.nonempty
  ofLiterals := Configuration.ofLiterals_mk.2
    (listOfLiterals_resolvent Pattern.listOfLiterals_clause _)

/-- **The pattern of a piece** (T0) of `Pat#` at the inner colours: the pattern of its object
(E5). -/
noncomputable def ofPiece (c : ProgrammeExecution (inside (programme Symbol)) Colour.IsInner) :
    Pattern Symbol :=
  ofObject (innerClassEquiv (programme Symbol) (congrFun values_programme) c)

/-- An object whose representative is a single instance of `i` has the pattern `i`. -/
theorem ofObject_eq_of_rep_eq_single {d : Object Symbol} {i : Pattern Symbol}
    (h : Execution.rep _ _ _ d = TranscendentalSyntax.Programme.single i) : ofObject d = i := by
  refine Pattern.ext ?_ ?_
  · show interactionDegree Pattern.degree (Execution.rep _ _ _ d) = i.degree
    rw [h]
    simp [interactionDegree, TranscendentalSyntax.Programme.single]
  · show Configuration.mk (Execution.resolvent _ _ _ d) = i.config
    rw [Execution.resolvent, h,
      ← mk_eq_mk_of_clauseVariant (AtOne.resolvent_single_variant Pattern.clause i)]
    exact Configuration.mk_out _

omit [DecidableEq Symbol] in
/-- The representative of the object of the single instance of a pattern is that instance: an
interaction isomorphic to it has no link, so it is a single instance, of the same pattern. -/
theorem rep_singleObject (p : Pattern Symbol) :
    Execution.rep _ _ _ (singleObject p) = TranscendentalSyntax.Programme.single p := by
  have h : Interaction.Isomorphic (TranscendentalSyntax.Programme.single p)
      (Execution.rep _ _ _ (singleObject p)) :=
    Execution.isomorphic_rep _ _ _ _ _
  obtain ⟨i, hi⟩ := AtOne.eq_single_of_links_eq_nil
    (Execution.rep_accepted _ _ _ (singleObject p)).admissible (links_eq_nil_of_isomorphic h rfl)
  rw [hi] at h ⊢
  rw [TranscendentalSyntax.Programme.eq_of_isomorphic_single h]

/-- An object without a link and with the pattern `p` is the object of the single instance of
`p`. -/
theorem eq_singleObject_of_links_eq_nil {d : Object Symbol}
    (hl : (Execution.rep _ _ _ d).links = []) {p : Pattern Symbol} (hp : ofObject d = p) :
    d = singleObject p := by
  obtain ⟨i, hi⟩ :=
    AtOne.eq_single_of_links_eq_nil (Execution.rep_accepted _ _ _ d).admissible hl
  rw [← (ofObject_eq_of_rep_eq_single hi).symm.trans hp]
  calc d = Execution.mk _ _ _ (Execution.rep _ _ _ d) (Execution.rep_accepted _ _ _ d) :=
        (Execution.mk_out _ _ _ d).symm
    _ = singleObject i := (Execution.mk_eq_mk_iff _ _).2 (by
        rw [hi]
        exact Interaction.Isomorphic.refl _)

/-- **The fibres** (T1; Paper I, the proof of Lemma A.15): the objects with the pattern `p` are
the single instance of `p`, with a trivial automorphism group and the weight `u(p)`, and the
derivations of `p`; so the weights of the pieces of `Pat_u#` at the inner colours with the
pattern `p`, each coloured index weighted as its pattern, add up to `û(p)`. -/
theorem transform_eq_tsum_ofPiece (u : Pattern Symbol → ℝ≥0∞) (p : Pattern Symbol) :
    transform u p = ∑' c : {c // ofPiece c = p},
      hiddenWeight (inside (programme Symbol)) (fun y => u y.1) Colour.IsInner c.1 := by
  have hPat : ∀ q, (programme Symbol).values q = Pattern.clause q := congrFun values_programme
  -- the pieces with the pattern `p` against the objects with the pattern `p` (E5, E6)
  have h₁ : ∑' c : {c // ofPiece c = p},
      hiddenWeight (inside (programme Symbol)) (fun y => u y.1) Colour.IsInner c.1 =
      ∑' d : {d : Object Symbol // ofObject d = p}, groupoidWeight u (Execution.rep _ _ _ d.1) := by
    rw [← ((innerClassEquiv (programme Symbol) hPat).subtypeEquiv
      (p := fun c => ofPiece c = p) (q := fun d => ofObject d = p) fun _ => Iff.of_eq rfl).tsum_eq]
    exact tsum_congr fun c => by
      rw [hiddenWeight_innerClassEquiv hPat u c.1, Equiv.subtypeEquiv_apply]
  -- the objects without a link: the single instance of `p`
  let s : Set {d : Object Symbol // ofObject d = p} := {d | (Execution.rep _ _ _ d.1).links = []}
  have hs : ∑' x : s, groupoidWeight u (Execution.rep _ _ _ x.1.1) = u p := by
    let x₀ : s := ⟨⟨singleObject p, ofObject_eq_of_rep_eq_single (rep_singleObject p)⟩,
      show (Execution.rep _ _ _ (singleObject p)).links = [] by rw [rep_singleObject]; rfl⟩
    rw [tsum_eq_single x₀ fun x hx => absurd (Subtype.ext (Subtype.ext
      (eq_singleObject_of_links_eq_nil (d := x.1.1) x.2 x.1.2))) hx]
    show groupoidWeight u (Execution.rep _ _ _ (singleObject p)) = u p
    rw [rep_singleObject, AtOne.groupoidWeight_single]
  -- the objects with a link: the derivations of `p`
  have hc : ∑' x : ↥sᶜ, groupoidWeight u (Execution.rep _ _ _ x.1.1) =
      ∑' d : p.Derivation, groupoidWeight u d.interaction :=
    (Equiv.mk (fun x : ↥sᶜ => (⟨x.1.1, x.2, (Pattern.ext_iff.1 x.1.2).1,
        (Pattern.ext_iff.1 x.1.2).2⟩ : p.Derivation))
      (fun d => ⟨⟨d.1, Pattern.ext d.2.2.1 d.2.2.2⟩, d.2.1⟩) (fun _ => rfl)
      (fun _ => rfl) : ↥sᶜ ≃ p.Derivation).tsum_eq fun d => groupoidWeight u d.interaction
  rw [h₁, transform, ← hs, ← hc]
  have hsplit := Summable.tsum_add_tsum_compl (s := s)
    (f := fun d => groupoidWeight u (Execution.rep _ _ _ d.1)) CompleteLattice.summable
    CompleteLattice.summable
  exact hsplit

end Pattern

/-! ## The identity of Lemma A.15 in coloured form, and soundness -/

section Transform

variable {Symbol : Type u} [DecidableEq Symbol]

/-- **The identity of Lemma A.15 in coloured form** (T2; Paper I, Lemma A.15, read through the
colouring by partners): for every programme `W` and every function `u` on patterns, the
coefficient of `(Pat_u + W)^cp_Sym`, written with `W` first, at a degree `n` and a labelled list
`R` is that of `W# + PatExt_û`, with each coloured index of `W` weighted as its index and of its
degree, at `R` read over the colours. -/
theorem gradedWeightedExecution_union_transform {κ : Type u} (W : Programme κ Symbol)
    (u : Pattern Symbol → ℝ≥0∞) (wW : κ → ℝ≥0∞) (nW : κ → ℕ) (n : ℕ)
    (R : LabelledClause Symbol) :
    gradedWeightedExecution (W.union (Pattern.programme Symbol)) (Sum.elim wW u)
        (Sum.elim nW Pattern.degree) (fun _ => True) n R =
      gradedWeightedExecution ((context W).union (Pattern.outerProgramme Symbol))
        (Sum.elim (fun y => wW y.1) (Pattern.transform u))
        (Sum.elim (fun y => nW y.1) Pattern.degree) (fun _ => True) n (origClause R) := by
  have hPat : ∀ p, (Pattern.programme Symbol).values p = Pattern.clause p :=
    congrFun Pattern.values_programme
  -- the colouring by partners (K5)
  have e₁ : gradedWeightedExecution ((context W).union (inside (Pattern.programme Symbol)))
      (Sum.elim (fun y => wW y.1) (fun y => u y.1))
      (Sum.elim (fun y => nW y.1) (fun y => Pattern.degree y.1)) (fun _ => True) n
        (origClause R) =
      gradedWeightedExecution (W.union (Pattern.programme Symbol)) (Sum.elim wW u)
        (Sum.elim nW Pattern.degree) (fun _ => True) n R := by
    have hw : (Sum.elim (fun y => wW y.1) (fun y => u y.1) :
        ContextIndex W ⊕ InsideIndex (Pattern.programme Symbol) → ℝ≥0∞) =
        fun y => Sum.elim wW u (decolourIndex y) := by
      funext y
      cases y <;> rfl
    have hd : (Sum.elim (fun y => nW y.1) (fun y => Pattern.degree y.1) :
        ContextIndex W ⊕ InsideIndex (Pattern.programme Symbol) → ℕ) =
        fun y => Sum.elim nW Pattern.degree (decolourIndex y) := by
      funext y
      cases y <;> rfl
    rw [hw, hd]
    exact gradedWeightedExecution_colour (W := W) (X := Pattern.programme Symbol)
      (fun _ => trivial) _ _ n R
  -- staging at the inner colours, which `W#` avoids
  have e₂ := gradedWeightedExecution_union_hide_or (X := inside (Pattern.programme Symbol))
    (B := fun _ => True) (context_avoids W) (fun y => u y.1) (fun y => wW y.1)
    (fun y => Pattern.degree y.1) (fun y => nW y.1) n (origClause R)
  simp only [or_true] at e₂
  -- relabelling the pieces by heads: their values are lists of literals
  have hlit : ∀ y, ListOfLiterals ((inside (Pattern.programme Symbol)).values y) := fun y => by
    rw [values_inside_eq hPat y]
    exact listOfLiterals_mapClause (Pattern.listOfLiterals_clause y.1)
  have e₃ := gradedWeightedExecution_union_headEmbed (W := context W)
    (P := (inside (Pattern.programme Symbol)).hide Colour.IsInner)
    (c := ((inside (Pattern.programme Symbol)).hide Colour.IsInner).values) (fun _ => rfl)
    (fun c => by rw [values_hide_inside]; exact listOfLiterals_resolvent hlit _)
    (fun _ => trivial)
    (Sum.elim (fun y => wW y.1)
      (hiddenWeight (inside (Pattern.programme Symbol)) (fun y => u y.1) Colour.IsInner))
    (Sum.elim (fun y => nW y.1)
      (classDegree (inside (Pattern.programme Symbol)) Colour.IsInner
        (fun y => Pattern.degree y.1)))
    n (origClause R)
  -- merging the pieces along their patterns: T1, E6 and E7
  have e₄ := gradedWeightedExecution_union_merge_of_variant (W := context W)
    (Z := headEmbed ((inside (Pattern.programme Symbol)).hide Colour.IsInner).values)
    (Q := Pattern.outerProgramme Symbol) (k := Pattern.ofPiece) (fun _ => Iff.rfl)
    (fun c => variant_byHeads ((values_hide_variant_outerClause hPat c).trans
      (variant_outerClause (clauseVariant_out_mk _))))
    (wW := fun y => wW y.1) (Pattern.transform_eq_tsum_ofPiece u) (nW := fun y => nW y.1)
    (nZ := classDegree (inside (Pattern.programme Symbol)) Colour.IsInner
      (fun y => Pattern.degree y.1))
    (nQ := Pattern.degree) (fun c => (classDegree_innerClassEquiv hPat Pattern.degree c).symm)
    (fun _ => True) n (origClause R)
  exact e₁.symm.trans (e₂.symm.trans (e₃.trans e₄))

/-- **Only through the transform** (T3; Paper I, the proof of Theorem 6.20, soundness): each
coefficient of `μ((Pat_u + W)^cp_Sym)` depends on `u` only through `û`. -/
theorem gradedWeightedExecution_union_programme_congr {u u' : Pattern Symbol → ℝ≥0∞}
    (h : Pattern.transform u = Pattern.transform u') {κ : Type u} (W : Programme κ Symbol)
    (wW : κ → ℝ≥0∞) (nW : κ → ℕ) (n : ℕ) (R : LabelledClause Symbol) :
    gradedWeightedExecution (W.union (Pattern.programme Symbol)) (Sum.elim wW u)
        (Sum.elim nW Pattern.degree) (fun _ => True) n R =
      gradedWeightedExecution (W.union (Pattern.programme Symbol)) (Sum.elim wW u')
        (Sum.elim nW Pattern.degree) (fun _ => True) n R := by
  rw [gradedWeightedExecution_union_transform, gradedWeightedExecution_union_transform, h]

variable {ι ι' : Type u} {X : Programme ι Symbol} {Y : Programme ι' Symbol} {wX : ι → ℝ≥0∞}
  {nX : ι → ℕ} {wY : ι' → ℝ≥0∞} {nY : ι' → ℕ} {H : Symbol → Prop}

/-- **Soundness, at labelled lists** (T4; Paper I, Theorem 6.20(1), the "if", in the finer
form): let the values of the residual programmes `Z` and `V` be literals and every degree of `X`
and `Y` at least `1`. If `û_Z = û_V`, then `(X + W)^cp` and `(Y + W)^cp` have the same
coefficients for every `W` free of `H`, with any weights and degrees, at every degree and labelled
clause. -/
theorem weightsEquivCp_of_transform_eq (hX : ∀ i, 1 ≤ nX i) (hY : ∀ i, 1 ≤ nY i)
    (hZ : LiteralValues X H) (hV : LiteralValues Y H)
    (h : Pattern.transform (residualSeries X wX nX H) =
      Pattern.transform (residualSeries Y wY nY H)) :
    WeightsEquivCp X wX nX Y wY nY H := by
  intro κ W hW wW nW n R
  rw [gradedWeightedExecution_union_patterns hW hX hZ wX wW nW n R,
    gradedWeightedExecution_union_patterns hW hY hV wY wW nW n R]
  exact gradedWeightedExecution_union_programme_congr h W wW nW n R

/-- **Soundness** (T4; Paper I, Theorem 6.20(1), the "if"): let the values of the residual
programmes `Z` and `V` be literals and every degree of `X` and `Y` at least `1`. If `û_Z = û_V`,
then `X ≃^{H,cp}_μ Y`, with the coefficients at Paper II's labelled configurations. -/
theorem configurationWeightsEquivCp_of_transform_eq (hX : ∀ i, 1 ≤ nX i) (hY : ∀ i, 1 ≤ nY i)
    (hZ : LiteralValues X H) (hV : LiteralValues Y H)
    (h : Pattern.transform (residualSeries X wX nX H) =
      Pattern.transform (residualSeries Y wY nY H)) :
    ConfigurationWeightsEquivCp X wX nX Y wY nY H :=
  (weightsEquivCp_of_transform_eq hX hY hZ hV h).configuration

end Transform

end Contraction
