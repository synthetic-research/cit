import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.TransformWeights

/-!
# Probes and their cappings

Paper I (Structure) at main 53df42cb, Theorem 6.20 (STR-120), *Full abstraction for weights*: the
probes of the proof of the "only if" of (1), for programmes whose groups are trivial, and their
cappings on the right side of the identity of Lemma A.15 (STR-255) in coloured form. The items
are labelled P1 to P3, as in the plan of the proof; T2 is that of
`TranscendentalSyntaxMathlib.Lists.AtOne.Prog.TransformWeights`.

* **Markers and the probe** (P1; `marker`, `marker_subst`, `marker_inj`, `capClause`,
  `mem_listHeads`, `ProbeIndex`, `probe`, `probe_avoids`, `markerItem`, `markerClause`): the
  marker `m_{f,s}(t)` is the term `(f, (ε, t))`, with the tag `ε` equal to `f` for `+` and to
  `(f, f)` for `-`, where the paper's is `(f, (ε_s, (t, nil)))`, with nil in its tags (reading
  R1). The cap of a sign `s` and a symbol `f` is `[f^{s̄}(x), m_{f,s}(x)]`. The probe `W_K` of a
  list `K` has the cap of each sign and symbol of a literal of `K`, the heads of `K`
  (`listHeads`), each labelled by itself; for `K` empty it has no clause (reading R2). It is free
  of every `H` on which `K` has no literal. The labelled list `M(K)` has, for each literal
  `f^s(t)` of `K`, the value `m_{f,s}(t)` with the label `m_{f,s}(x)`.
* **Markers reflect variants** (P2; `markerClause_variant_iff`, `variant_of_configuration_eq`,
  `configuration_markerClause_eq_iff`): for lists of literals, `M(L)` and `M(K)` are variants that
  keep the labels exactly when `L` and `K` are variants, and so are their labelled
  configurations, whose labels are read up to renaming. A renaming that carries one label
  `m_{f,s}(x)` to another fixes it, as `x` is the variable `0`; so a labelled list whose labels are
  literals or such markers, with the labelled configuration of a list whose labels are such
  markers, is a variant of it that keeps the labels. Along the colours, variants are reflected
  by `variant_of_origClause`.
* **Cappings** (P3; `outerCap`, `colouredProbe`, `probeCapping`, `CapsMatch`,
  `accepted_probeCapping`, `principal_probeUnifier`, `residual_probeCapping_variant`,
  `interactionDegree_probeCapping`): on `W_K# + PatExt`, the right side of T2 at `W := W_K`, the
  capping of a pattern `q` by caps `κ` has one instance of `q`, then, for each position `j` of its
  list, the cap `κ j` with its literal coloured `(outer f s)⁻`, joined to the literal at `j`,
  coloured `(outer f s)⁺`. When the cap at each position has the sign and the symbol of its
  literal (`CapsMatch`), the capping is accepted on all symbols. Its principal unifier sends the
  variable of the cap at `j` to the argument of the literal at `j`, renamed by the first instance
  (`probeUnifier`, on the model of `AtOne.principal_capUnifier`); so its residual is a variant of
  `M(q.clause)` read over the colours, and with caps of degree `1` its degree is
  `q.degree + |q.clause|`.

Readings:
* R1. By Paper I's notation for applications, its marker `m_{f,s}(t) = f(ε_s, t)` is the term
  `(f, (ε_s, (t, nil)))`, with `ε_+ := nil` and `ε_- := (nil, nil)`. The marker here differs in
  two ways: its tag has the symbol `f` in place of nil, `ε_+ := f` and `ε_- := (f, f)`, as the
  symbols have no designated nil; and it has no terminating nil, `(f, (ε, t))`. No designated
  constant is needed, since what the proofs use is that the marker is a plain term, that it
  determines `f`, `s` and `t` (`marker_inj`), and that its tag is ground, so that a substitution
  acts on `t` alone (`marker_subst`). Freedom from `H` never depended on the tag:
  `Programme.Avoids` reads only the literals of the requirement, which in `W_K` are the
  `f^{s̄}(x)` of the heads `(f, s)` of `K` (`probe_avoids`).
* R2. There is one probe for each list. The list `[]` gives the probe with no clause, the paper's
  empty programme up to the type of its indices, so one statement covers the paper's two cases.

Core declarations used: `Term.subst`, `Term.subst_var`, `Term.subst_rename`, `Term.rename`,
`Item.subst`, `Item.subst_var`, `Item.rename`, `Literal.subst`, `Clause.subst`, `Clause.InstanceOf`,
`Clause.Variant`, `Sign.flip`, `Programme.clauses`, `Programme.labels`, `Programme.embed`,
`Programme.embed_values`, `Programme.embed_labels`, `Programme.requirement_embed`,
`Programme.Avoids`, `Programme.union`, `Programme.values`, `Programme.labelledAt`,
`Programme.residualWith`, `Programme.residual`, `Programme.residualWith_instantiate`,
`Programme.literal_values_of_labels`, `Programme.Accepted`, `Programme.Accepted.solvable`,
`LabelledItem.ext`, `LabelledItem.self`, `LabelledItem.instantiate`,
`LabelledItem.instantiate_value`, `LabelledItem.instantiate_label`,
`LabelledItem.instantiate_instantiate`, `LabelledClause.instantiate`,
`LabelledClause.instantiate_instantiate`, `LabelledClause.instantiate_var`,
`LabelledClause.InstanceOf`, `LabelledClause.Variant`, `LabelledClause.Variant.of_perm`,
`LabelledClause.Variant.trans`, `Interaction.item`, `Interaction.literal`,
`Interaction.literal_eq_some`, `Interaction.argument`, `Interaction.equations`,
`Interaction.endpoints`, `Interaction.mem_endpoints`, `Interaction.unlinked`,
`Interaction.mem_unlinked`, `Interaction.unlinked_nodup`, `Interaction.mem_occurrences_iff`,
`Interaction.unifier`, `Interaction.unifier_principal`, `Interaction.solvable_iff_unifier`,
`Interaction.Reaches`, `slot`, `slot_inj`, `FiniteUnification.Equation`,
`FiniteUnification.Principal`. Package declarations used: `Item.head`, `Item.arg`, `listHeads`,
`ListOfLiterals`, `Label.mk`, `Label.mk_eq_mk`, `LabelledExpression.ext`,
`LabelledExpression.rename`, `LabelledItem.toExpression`, `LabelledClause.configuration`,
`LabelledClause.configuration_eq_of_variant`, `LabelledConfiguration.mk_eq_mk`,
`AtOne.Term.mapSymbols`, `AtOne.Term.mapSymbols_var`, `interactionDegree`, `LinksAtInstances`, from
`Patterns.lean` `Pattern`, `Pattern.clause`, `Pattern.degree`, `Pattern.listOfLiterals_clause`, from
`PatternWeights.lean` `values_headEmbed`, from `PartnerColouring.lean` `Colour`, `mapLiteral`,
`mapItem`, `mapLabelled`, `mapLabelled_value`, `mapLabelled_label`, `mapClause`,
`getElem?_mapClause`, `values_mapLabelledClause`, `insideHead`, `contextHead`, `IsLiteralAt`,
`OuterPositions`, `ContextIndex`, `context`, from `PartnerColouringClasses.lean` `origClause`, from
`InnerColours.lean` `outerClause`, and from `TransformWeights.lean` `Pattern.outerProgramme`.
Constructors, generated lemmas, and the fields of terms, literals, items, occurrences, interactions
and labelled items and expressions are not listed.
-/

namespace Contraction

open TranscendentalSyntax PartnerColouring FiniteUnification
open scoped ENNReal

universe u

variable {Symbol : Type u}

/-! ## Markers and the probe -/

section Markers

/-- The tag of a sign at a symbol `f`: `f` for `+` and `(f, f)` for `-`, in place of the paper's
`ε_s`, built from nil (reading R1). -/
def markerTag (f : Symbol) : Sign → Term Symbol
  | .pos => .symbol f
  | .neg => .pair (.symbol f) (.symbol f)

/-- **The marker** `m_{f,s}(t)` (P1; Paper I, the proof of Theorem 6.20): the term
`(f, (tag, t))`. The paper's `f(ε_s, t)` is `(f, (ε_s, (t, nil)))`; here the tag has `f` in place
of nil, and there is no terminating nil (reading R1). -/
def marker (f : Symbol) (s : Sign) (t : Term Symbol) : Term Symbol :=
  .pair (.symbol f) (.pair (markerTag f s) t)

/-- A substitution goes inside a marker, as the tag is ground. -/
@[simp] theorem marker_subst (f : Symbol) (s : Sign) (t : Term Symbol) (σ : ℕ → Term Symbol) :
    (marker f s t).subst σ = marker f s (t.subst σ) := by
  cases s <;> rfl

/-- A marker determines its symbol, its sign and its term. -/
theorem marker_inj {f f' : Symbol} {s s' : Sign} {t t' : Term Symbol}
    (h : marker f s t = marker f' s' t') : f = f' ∧ s = s' ∧ t = t' := by
  simp only [marker, Term.pair.injEq, Term.symbol.injEq] at h
  obtain ⟨rfl, htag, rfl⟩ := h
  refine ⟨rfl, ?_, rfl⟩
  cases s <;> cases s' <;> simp_all [markerTag]

/-- **The cap** `[f^{s̄}(x), m_{f,s}(x)]` of a sign `s` and a symbol `f` (P1). -/
def capClause (q : Sign × Symbol) : Clause Symbol :=
  [.literal ⟨q.1.flip, q.2, .var 0⟩, .term (marker q.2 q.1 (.var 0))]

/-- The heads of a list in literal form: a sign and a symbol are a head exactly when they are
those of a literal of the list. -/
theorem mem_listHeads {K : Clause Symbol} {q : Sign × Symbol} :
    q ∈ listHeads K ↔ ∃ a : Literal Symbol, Item.literal a ∈ K ∧ (a.sign, a.symbol) = q := by
  show (∃ x ∈ K, Item.head x = some q) ↔ _
  constructor
  · rintro ⟨x, hx, hq⟩
    cases x with
    | term t => simp [Item.head] at hq
    | literal a => exact ⟨a, hx, Option.some.inj hq⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ha, rfl⟩

/-- The indices of the probe of `K`: its heads, the signs and symbols of its literals. -/
abbrev ProbeIndex (K : Clause Symbol) : Type u :=
  ↥(listHeads K)

/-- **The probe** `W_K` (P1; Paper I, the proof of Theorem 6.20): the plain programme with the cap
of each sign and symbol of a literal of `K`. For `K` empty it has no clause, the paper's empty
programme up to the type of its indices (reading R2). -/
def probe (K : Clause Symbol) : Programme (ProbeIndex K) Symbol :=
  Programme.embed fun q => capClause q.1

/-- The values of the probe are its caps. -/
theorem values_probe (K : Clause Symbol) (q : ProbeIndex K) :
    (probe K).values q = capClause q.1 :=
  congrFun (Programme.embed_values _) q

/-- The labels of the probe are its caps. -/
theorem labels_probe (K : Clause Symbol) (q : ProbeIndex K) :
    (probe K).labels q = capClause q.1 :=
  congrFun (Programme.embed_labels _) q

/-- **The probe of a list with no literal on `H` is free of `H`** (P1). -/
theorem probe_avoids {K : Clause Symbol} {H : Symbol → Prop}
    (hK : ∀ a : Literal Symbol, Item.literal a ∈ K → ¬ H a.symbol) : (probe K).Avoids H := by
  intro a ha
  obtain ⟨b, ⟨q, hb⟩, hab⟩ := Programme.requirement_embed.1 ha
  obtain ⟨c, hc, hcq⟩ := mem_listHeads.1 q.2
  simp only [capClause, List.mem_cons, Item.literal.injEq, reduceCtorEq, List.not_mem_nil,
    or_false] at hb
  subst hb
  rw [hab.2.1, ← hcq]
  exact hK c hc

/-- The labelled item of a literal `f^s(t)` in `M(K)`: the marker `m_{f,s}(t)`, labelled by
`m_{f,s}(x)`; a term stays itself. -/
def markerItem : Item Symbol → LabelledItem Symbol
  | .literal a =>
    { value := .term (marker a.symbol a.sign a.arg)
      label := .term (marker a.symbol a.sign (.var 0))
      isInstance := ⟨fun _ => a.arg, by simp [Item.subst]⟩ }
  | .term t => LabelledItem.self (.term t)

/-- **The labelled list `M(K)`** (P1; Paper I, the proof of Theorem 6.20): the markers of the
literals of `K`, each labelled by the marker of its head. -/
def markerClause (K : Clause Symbol) : LabelledClause Symbol :=
  K.map markerItem

end Markers

/-! ## Markers reflect variants -/

section Reflection

/-- A substitution keeps a list of literals one. -/
theorem ListOfLiterals.subst {L : Clause Symbol} (hL : ListOfLiterals L)
    (ρ : ℕ → Term Symbol) : ListOfLiterals (L.subst ρ) := by
  intro x hx
  simp only [Clause.subst, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨a, rfl⟩ := hL y hy
  exact ⟨_, rfl⟩

/-- Instantiating the marker of a literal gives the marker of its instance. -/
theorem markerItem_instantiate (ρ : ℕ → Term Symbol) (a : Literal Symbol) :
    (markerItem (.literal a)).instantiate ρ = markerItem (.literal (a.subst ρ)) :=
  LabelledItem.ext (by simp [markerItem, Item.subst]) rfl

/-- Instantiating `M(L)` is taking `M` of the instance. -/
theorem markerClause_instantiate {L : Clause Symbol} (hL : ListOfLiterals L)
    (ρ : ℕ → Term Symbol) : (markerClause L).instantiate ρ = markerClause (L.subst ρ) := by
  simp only [markerClause, LabelledClause.instantiate, Clause.subst, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨a, rfl⟩ := hL x hx
  exact markerItem_instantiate ρ a

/-- The sign read off a tag. -/
def tagSign : Term Symbol → Sign
  | .pair _ _ => .neg
  | _ => .pos

/-- The literal read off a marker: `f^s(t)` from `m_{f,s}(t)`; any other item stays itself. -/
def unmark : Item Symbol → Item Symbol
  | .term (.pair (.symbol f) (.pair g t)) => .literal ⟨tagSign g, f, t⟩
  | x => x

/-- The literal read off the marker of a literal is the literal. -/
theorem unmark_value_markerItem (a : Literal Symbol) :
    unmark (markerItem (.literal a)).value = .literal a := by
  obtain ⟨s, f, t⟩ := a
  cases s <;> rfl

/-- The values of `M(L)` give back `L`. -/
theorem map_unmark_markerClause {L : Clause Symbol} (hL : ListOfLiterals L) :
    ((markerClause L).map LabelledItem.value).map unmark = L := by
  simp only [markerClause, List.map_map]
  conv_rhs => rw [← List.map_id L]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨a, rfl⟩ := hL x hx
  exact unmark_value_markerItem a

/-- **Markers reflect variants** (P2): for lists of literals, `M(L)` and `M(K)` are variants that
keep the labels exactly when `L` and `K` are variants. -/
theorem markerClause_variant_iff {L K : Clause Symbol} (hL : ListOfLiterals L)
    (hK : ListOfLiterals K) :
    LabelledClause.Variant (markerClause L) (markerClause K) ↔ Clause.Variant L K := by
  have key : ∀ {L K : Clause Symbol}, ListOfLiterals L → ListOfLiterals K →
      (LabelledClause.InstanceOf (markerClause L) (markerClause K) ↔
        Clause.InstanceOf L K) := by
    intro L K hL hK
    constructor
    · rintro ⟨ρ, hρ⟩
      refine ⟨ρ, ?_⟩
      rw [markerClause_instantiate hL] at hρ
      have := (hρ.map LabelledItem.value).map unmark
      rwa [map_unmark_markerClause (hL.subst ρ), map_unmark_markerClause hK] at this
    · rintro ⟨ρ, hρ⟩
      exact ⟨ρ, by rw [markerClause_instantiate hL]; exact hρ.map markerItem⟩
  exact ⟨fun h => ⟨(key hL hK).1 h.1, (key hK hL).1 h.2⟩,
    fun h => ⟨(key hL hK).2 h.1, (key hK hL).2 h.2⟩⟩

/-- A labelled item labelled by the marker of a head, `m_{f,s}(x)` with `x` the variable `0`. -/
def MarkerLabelled (l : LabelledItem Symbol) : Prop :=
  ∃ f s, l.label = .term (marker f s (.var 0))

/-- The marker of a literal is labelled by the marker of its head. -/
theorem markerLabelled_markerItem (a : Literal Symbol) : MarkerLabelled (markerItem (.literal a)) :=
  ⟨a.symbol, a.sign, rfl⟩

/-- Every item of `M(L)`, for a list of literals `L`, is labelled by the marker of a head. -/
theorem markerLabelled_of_mem_markerClause {L : Clause Symbol} (hL : ListOfLiterals L)
    {l : LabelledItem Symbol} (hl : l ∈ markerClause L) : MarkerLabelled l := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
  obtain ⟨a, rfl⟩ := hL x hx
  exact markerLabelled_markerItem a

/-- Two labels that are markers of heads and renamings of each other are equal: the renaming
fixes the variable `0`. -/
theorem label_eq_of_mk_eq {l l' : LabelledItem Symbol} (hl : MarkerLabelled l)
    (hl' : MarkerLabelled l') (h : Label.mk l.label = Label.mk l'.label) : l.label = l'.label := by
  obtain ⟨f, s, hf⟩ := hl
  obtain ⟨f', s', hf'⟩ := hl'
  obtain ⟨π, hπ⟩ := Label.mk_eq_mk.1 h
  rw [hf, hf'] at hπ ⊢
  simp only [Item.rename, Item.subst, marker_subst, Term.subst_var, Item.term.injEq] at hπ
  obtain ⟨rfl, rfl, -⟩ := marker_inj hπ
  rfl

/-- Renaming the value of a labelled item renames its labelled expression. -/
theorem toExpression_instantiate (σ : Equiv.Perm ℕ) (l : LabelledItem Symbol) :
    LabelledItem.toExpression (l.instantiate fun y => .var (σ y)) =
      (LabelledItem.toExpression l).rename σ :=
  LabelledExpression.ext rfl rfl

/-- **Labelled configurations reflect variants at markers** (P2): if every label of `M` is the
marker of a head, and every label of `R` is a literal or the marker of a head, then `R` and `M`
with the same labelled configuration are variants that keep the labels. -/
theorem variant_of_configuration_eq {R M : LabelledClause Symbol}
    (hR : ∀ l ∈ R, (∃ a, l.label = .literal a) ∨ MarkerLabelled l)
    (hM : ∀ l ∈ M, MarkerLabelled l)
    (h : LabelledClause.configuration R = LabelledClause.configuration M) :
    LabelledClause.Variant R M := by
  obtain ⟨σ, hσ⟩ := LabelledConfiguration.mk_eq_mk.1 h
  have hmap : (R.map LabelledItem.toExpression).map (LabelledExpression.rename σ) =
      (R.map (LabelledItem.instantiate fun y => .var (σ y))).map LabelledItem.toExpression := by
    simp only [List.map_map]
    exact List.map_congr_left fun l _ => (toExpression_instantiate σ l).symm
  rw [hmap] at hσ
  -- every item of the renamed `R` is labelled by the marker of a head
  have hR' : ∀ l ∈ R.map (LabelledItem.instantiate fun y => .var (σ y)), MarkerLabelled l := by
    intro l hl
    obtain ⟨m, hm, hml⟩ := List.mem_map.1 (hσ.subset (List.mem_map_of_mem hl))
    have hlab : Label.mk m.label = Label.mk l.label := congrArg LabelledExpression.label hml
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
    rcases hR l₀ hl₀ with ⟨a, ha⟩ | h₀
    · exfalso
      obtain ⟨f, s, hf⟩ := hM m hm
      obtain ⟨π, hπ⟩ := Label.mk_eq_mk.1 hlab
      rw [LabelledItem.instantiate_label, ha, hf] at hπ
      simp [Item.rename, Item.subst] at hπ
    · exact h₀
  have hinj : Set.InjOn (LabelledItem.toExpression (Symbol := Symbol))
      {l | MarkerLabelled l} := by
    intro l hl l' hl' he
    exact LabelledItem.ext (congrArg LabelledExpression.value he)
      (label_eq_of_mk_eq hl hl' (congrArg LabelledExpression.label he))
  have : Nonempty (LabelledItem Symbol) := ⟨LabelledItem.self (.term (.var 0))⟩
  let g := Function.invFunOn (LabelledItem.toExpression (Symbol := Symbol))
    {l | MarkerLabelled l}
  have hg : ∀ {L : LabelledClause Symbol}, (∀ l ∈ L, MarkerLabelled l) →
      (L.map LabelledItem.toExpression).map g = L := by
    intro L hL
    rw [List.map_map]
    conv_rhs => rw [← List.map_id L]
    exact List.map_congr_left fun l hl => hinj.leftInvOn_invFunOn (hL l hl)
  have hperm : (R.map (LabelledItem.instantiate fun y => .var (σ y))).Perm M := by
    have := hσ.map g
    rwa [hg hR', hg hM] at this
  refine ⟨⟨fun y => .var (σ y), hperm⟩, ⟨fun y => .var (σ.symm y), ?_⟩⟩
  have hback : (R.map (LabelledItem.instantiate fun y => .var (σ y))).map
      (LabelledItem.instantiate fun y => .var (σ.symm y)) = R := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id R]
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_apply, LabelledItem.instantiate_instantiate, Term.subst_var,
      Equiv.symm_apply_apply, id]
    exact LabelledItem.ext (Item.subst_var l.value) rfl
  have := (hperm.map (LabelledItem.instantiate fun y => .var (σ.symm y))).symm
  rw [hback] at this
  exact this

/-- **Labelled configurations of markers** (P2): for lists of literals, `M(L)` and `M(K)` have the
same labelled configuration exactly when `L` and `K` are variants. -/
theorem configuration_markerClause_eq_iff {L K : Clause Symbol} (hL : ListOfLiterals L)
    (hK : ListOfLiterals K) :
    LabelledClause.configuration (markerClause L) = LabelledClause.configuration (markerClause K) ↔
      Clause.Variant L K := by
  constructor
  · intro h
    exact (markerClause_variant_iff hL hK).1 (variant_of_configuration_eq
      (fun l hl => Or.inr (markerLabelled_of_mem_markerClause hL hl))
      (fun l hl => markerLabelled_of_mem_markerClause hK hl) h)
  · intro h
    exact LabelledClause.configuration_eq_of_variant ((markerClause_variant_iff hL hK).2 h)

/-- Instantiating by an injective renaming gives a variant that keeps the labels. -/
theorem LabelledClause.variant_instantiate_rename {f : ℕ → ℕ} (hf : Function.Injective f)
    (R : LabelledClause Symbol) :
    LabelledClause.Variant (R.instantiate fun y => .var (f y)) R := by
  refine ⟨⟨fun y => .var (Function.invFun f y), ?_⟩, ⟨fun y => .var (f y), List.Perm.refl _⟩⟩
  rw [LabelledClause.instantiate_instantiate]
  simp only [Term.subst_var, Function.leftInverse_invFun hf _]
  rw [LabelledClause.instantiate_var]

end Reflection

/-- Residuals with two principal unifiers of the equations are variants that keep the labels. -/
theorem residualWith_variant_of_principal {ι' : Type*} {S : Type*} {Y : Programme ι' S}
    {δ : Interaction ι'} {μ ν : ℕ → Term S} (hμ : Principal (δ.equations Y.values) μ)
    (hν : Principal (δ.equations Y.values) ν) :
    LabelledClause.Variant (Y.residualWith δ μ) (Y.residualWith δ ν) := by
  have key : ∀ {μ ν : ℕ → Term S}, Principal (δ.equations Y.values) μ →
      Principal (δ.equations Y.values) ν →
      LabelledClause.InstanceOf (Y.residualWith δ μ) (Y.residualWith δ ν) := by
    intro μ ν hμ hν
    obtain ⟨θ, hθ⟩ := hμ.2 ν hν.1
    refine ⟨θ, ?_⟩
    rw [Programme.residualWith_instantiate,
      show (fun v => (μ v).subst θ) = ν from funext fun v => (hθ v).symm]
  exact ⟨key hμ hν, key hν hμ⟩

/-! ## The coloured probe and its cappings -/

section Cappings

variable {K : Clause Symbol}

/-- The index of `W_K#` at the cap of `q` with its literal outer, coloured `(outer f s)⁻`. -/
def outerCap (q : ProbeIndex K) : ContextIndex (probe K) :=
  ⟨q, ⟨fun k => decide (k = 0), fun k hk => by
    rw [of_decide_eq_true hk, values_probe]
    exact ⟨_, rfl⟩⟩⟩

/-- An index of `W_K#` whose literal is outer is the outer cap of its index: a cap has no other
literal. -/
theorem eq_outerCap {y : ContextIndex (probe K)} (hy : y.2.1 0 = true) : y = outerCap y.1 := by
  obtain ⟨q, χ, hχ⟩ := y
  have hχ' : χ = fun k => decide (k = 0) := by
    funext k
    cases k with
    | zero => simpa using hy
    | succ k =>
      cases h : χ (k + 1) with
      | false => simp
      | true =>
        exfalso
        obtain ⟨a, ha⟩ := hχ _ h
        rw [values_probe] at ha
        cases k <;> simp [capClause] at ha
  subst hχ'
  rfl

variable (K) in
/-- The programme `W_K# + PatExt` of the right side of T2 for the probe of `K`. -/
noncomputable abbrev colouredProbe :
    Programme (ContextIndex (probe K) ⊕ Pattern Symbol) (Colour Symbol) :=
  (context (probe K)).union (Pattern.outerProgramme Symbol)

/-- The labelled items of `W_K#` at a cap: those of the cap, coloured at its outer positions. -/
theorem getElem?_clauses_colouredProbe_inl (y : ContextIndex (probe K)) (k : ℕ) :
    ((colouredProbe K).clauses (.inl y))[k]? = ((capClause y.1.1)[k]?).map
      fun x => mapLabelled (contextHead (y.2.1 k)) Colour.orig (LabelledItem.self x) := by
  show (((capClause y.1.1).map LabelledItem.self).mapIdx
    fun k l => mapLabelled (contextHead (y.2.1 k)) Colour.orig l)[k]? = _
  rw [List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
  rfl

/-- The values of `W_K#` at a cap: the items of the cap, coloured at its outer positions. -/
theorem getElem?_values_colouredProbe_inl (y : ContextIndex (probe K)) (k : ℕ) :
    ((colouredProbe K).values (.inl y))[k]? =
      (capClause y.1.1)[k]?.map (mapItem (contextHead (y.2.1 k)) Colour.orig) := by
  have h : (colouredProbe K).values (.inl y) =
      mapClause (fun k => contextHead (y.2.1 k)) Colour.orig ((probe K).values y.1) :=
    values_mapLabelledClause _ _ _
  rw [h, getElem?_mapClause]
  exact congrArg (fun c : Clause Symbol => c[k]?.map (mapItem (contextHead (y.2.1 k)) Colour.orig))
    (values_probe K y.1)

/-- The values of `PatExt` at a pattern: its list with every literal coloured outer. -/
theorem getElem?_values_colouredProbe_inr (p : Pattern Symbol) (k : ℕ) :
    ((colouredProbe K).values (.inr p))[k]? =
      p.clause[k]?.map (mapItem (insideHead true) Colour.orig) := by
  have h : (colouredProbe K).values (.inr p) = outerClause p.clause :=
    values_headEmbed (fun q : Pattern Symbol => outerClause q.clause) p
  rw [h, outerClause, List.getElem?_map]

variable (p : Pattern Symbol) (κ : Fin p.clause.length → ProbeIndex K)

/-- **The capping** `δ_{p,κ}` (P3; Paper I, the proof of Theorem 6.20): one instance of the
pattern `p`, then the outer cap of `κ j` for each position `j` of its list, the literal of the
cap joined to the literal at `j`. -/
noncomputable def probeCapping : Interaction (ContextIndex (probe K) ⊕ Pattern Symbol) :=
  ⟨.inr p :: List.ofFn (fun j => .inl (outerCap (κ j))),
    (List.range p.clause.length).map fun j => (⟨0, j⟩, ⟨j + 1, 0⟩)⟩

/-- The caps of `κ` match the literals of `p`: the cap at `j` has the sign and the symbol of the
literal at `j`. -/
def CapsMatch : Prop :=
  ∀ (j : Fin p.clause.length) (a : Literal Symbol), p.clause[(j : ℕ)]? = some (.literal a) →
    (κ j).1 = (a.sign, a.symbol)

/-- A capping has one instance for its pattern and one for each position of its list. -/
theorem probeCapping_length : (probeCapping p κ).instances.length = p.clause.length + 1 := by
  simp [probeCapping]

/-- The links of a capping join each position `j` of the pattern to the cap at `j + 1`. -/
theorem mem_probeCapping_links {l : Link} :
    l ∈ (probeCapping p κ).links ↔ ∃ j < p.clause.length, l = (⟨0, j⟩, ⟨j + 1, 0⟩) := by
  simp only [probeCapping, List.mem_map, List.mem_range]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩⟩

/-- The first instance of a capping is its pattern. -/
theorem instances_probeCapping_zero : (probeCapping p κ).instances[0]? = some (.inr p) := rfl

/-- The instance at `j + 1` of a capping is the outer cap of `κ j`. -/
theorem instances_probeCapping_succ {j : ℕ} (hj : j < p.clause.length) :
    (probeCapping p κ).instances[j + 1]? = some (.inl (outerCap (κ ⟨j, hj⟩))) := by
  simp [probeCapping, hj]

/-- A capping has no instance past its caps. -/
theorem instances_probeCapping_succ_of_le {j : ℕ} (hj : p.clause.length ≤ j) :
    (probeCapping p κ).instances[j + 1]? = none := by
  simp only [probeCapping, List.getElem?_cons_succ, List.getElem?_ofFn]
  exact dite_eq_right_iff.2 fun h => absurd h (by omega)

/-- The items of the pattern of a capping: its list, coloured outer. -/
theorem item_probeCapping_zero (k : ℕ) :
    (probeCapping p κ).item (colouredProbe K).values ⟨0, k⟩ =
      p.clause[k]?.map (mapItem (insideHead true) Colour.orig) := by
  show ((probeCapping p κ).instances[0]?).bind (fun i => ((colouredProbe K).values i)[k]?) = _
  rw [instances_probeCapping_zero, Option.bind_some, getElem?_values_colouredProbe_inr]

/-- The items of the cap at `j + 1` of a capping, coloured outer at its literal. -/
theorem item_probeCapping_cap {j : ℕ} (hj : j < p.clause.length) (k : ℕ) :
    (probeCapping p κ).item (colouredProbe K).values ⟨j + 1, k⟩ =
      (capClause (κ ⟨j, hj⟩).1)[k]?.map (mapItem (contextHead (decide (k = 0))) Colour.orig) := by
  show ((probeCapping p κ).instances[j + 1]?).bind
    (fun i => ((colouredProbe K).values i)[k]?) = _
  rw [instances_probeCapping_succ p κ hj, Option.bind_some, getElem?_values_colouredProbe_inl]
  rfl

/-- A capping has no item past its caps. -/
theorem item_probeCapping_succ_of_le {j : ℕ} (hj : p.clause.length ≤ j) (k : ℕ) :
    (probeCapping p κ).item (colouredProbe K).values ⟨j + 1, k⟩ = none := by
  show ((probeCapping p κ).instances[j + 1]?).bind
    (fun i => ((colouredProbe K).values i)[k]?) = none
  rw [instances_probeCapping_succ_of_le p κ hj, Option.bind_none]

/-- The argument at a position of the pattern of a capping, coloured and renamed. -/
theorem argument_probeCapping_zero {j : ℕ} (hj : j < p.clause.length) :
    (probeCapping p κ).argument (colouredProbe K).values ⟨0, j⟩ =
      some ((AtOne.Term.mapSymbols Colour.orig (Item.arg p.clause[j])).rename (slot 0)) := by
  obtain ⟨b, hb⟩ := p.listOfLiterals_clause _ (List.getElem_mem hj)
  simp only [Interaction.argument, Interaction.literal, item_probeCapping_zero,
    List.getElem?_eq_getElem hj, hb, Option.map_some, Option.bind_some]
  rfl

/-- The argument of the literal of the cap at `j + 1`: its variable, renamed. -/
theorem argument_probeCapping_succ {j : ℕ} (hj : j < p.clause.length) :
    (probeCapping p κ).argument (colouredProbe K).values ⟨j + 1, 0⟩ =
      some (.var (slot (j + 1) 0)) := by
  simp only [Interaction.argument, Interaction.literal, item_probeCapping_cap p κ hj]
  rfl

/-- The equations of a capping: at each position `j`, the argument of the pattern there
against the variable of the cap at `j + 1`. -/
theorem mem_probeCapping_equations {e : Equation (Colour Symbol)} :
    e ∈ (probeCapping p κ).equations (colouredProbe K).values ↔
      ∃ j, ∃ hj : j < p.clause.length,
        e = ((AtOne.Term.mapSymbols Colour.orig (Item.arg p.clause[j])).rename (slot 0),
          .var (slot (j + 1) 0)) := by
  rw [Interaction.equations, List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, he⟩
    obtain ⟨j, hj, rfl⟩ := (mem_probeCapping_links p κ).1 hl
    rw [argument_probeCapping_zero p κ hj, argument_probeCapping_succ p κ hj] at he
    exact ⟨j, hj, (Option.some.inj he).symm⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨_, (mem_probeCapping_links p κ).2 ⟨j, hj, rfl⟩, ?_⟩
    simp only
    rw [argument_probeCapping_zero p κ hj, argument_probeCapping_succ p κ hj]

/-- The substitution of a capping: the variable of the cap at `j`, renamed by its instance, is
set to the argument of the literal at `j`, coloured and renamed by the first instance. -/
noncomputable def probeUnifier (x : ℕ) : Term (Colour Symbol) := by
  classical exact
    if h : ∃ j : Fin p.clause.length, slot ((j : ℕ) + 1) 0 = x then
      (AtOne.Term.mapSymbols Colour.orig (Item.arg p.clause[(h.choose : ℕ)])).rename (slot 0)
    else .var x

/-- The substitution of a capping at the variable of the cap at `j + 1`. -/
theorem probeUnifier_cap (j : Fin p.clause.length) :
    probeUnifier p (slot ((j : ℕ) + 1) 0) =
      (AtOne.Term.mapSymbols Colour.orig (Item.arg p.clause[(j : ℕ)])).rename (slot 0) := by
  have h : ∃ j' : Fin p.clause.length, slot ((j' : ℕ) + 1) 0 = slot ((j : ℕ) + 1) 0 := ⟨j, rfl⟩
  have hc : h.choose = j := Fin.ext (by have := (slot_inj.1 h.choose_spec).1; omega)
  rw [probeUnifier, dite_eq_left h]
  simp only [hc]

/-- The substitution of a capping fixes every other variable. -/
theorem probeUnifier_of_forall_ne {x : ℕ}
    (hx : ∀ j : Fin p.clause.length, slot ((j : ℕ) + 1) 0 ≠ x) : probeUnifier p x = .var x := by
  have h : ¬ ∃ j : Fin p.clause.length, slot ((j : ℕ) + 1) 0 = x := fun ⟨j, hj⟩ => hx j hj
  rw [probeUnifier, dite_eq_right h]

/-- The substitution of a capping fixes the variables of its pattern. -/
theorem probeUnifier_slot_zero (y : ℕ) : probeUnifier p (slot 0 y) = .var (slot 0 y) :=
  probeUnifier_of_forall_ne p fun j hj => by have := (slot_inj.1 hj).1; omega

/-- **The substitution of a capping is a principal unifier** of its equations. -/
theorem principal_probeUnifier :
    Principal ((probeCapping p κ).equations (colouredProbe K).values) (probeUnifier p) := by
  refine ⟨fun e he => ?_, fun ν hν => ⟨ν, fun x => ?_⟩⟩
  · obtain ⟨j, hj, rfl⟩ := (mem_probeCapping_equations p κ).1 he
    show ((AtOne.Term.mapSymbols Colour.orig (Item.arg p.clause[j])).rename (slot 0)).subst
      (probeUnifier p) = probeUnifier p (slot (j + 1) 0)
    rw [Term.subst_rename, probeUnifier_cap p ⟨j, hj⟩]
    simp only [probeUnifier_slot_zero]
    rfl
  · classical
    by_cases h : ∃ j : Fin p.clause.length, slot ((j : ℕ) + 1) 0 = x
    · obtain ⟨j, rfl⟩ := h
      rw [probeUnifier_cap p j]
      have := hν _ ((mem_probeCapping_equations p κ).2 ⟨j, j.2, rfl⟩)
      simpa using this.symm
    · rw [probeUnifier_of_forall_ne p fun j hj => h ⟨j, hj⟩]
      simp

/-- The linked occurrences of a capping: the positions of its pattern and the literals of
its caps. -/
theorem mem_probeCapping_endpoints {o : Occurrence} :
    o ∈ (probeCapping p κ).endpoints ↔
      (o.inst = 0 ∧ o.pos < p.clause.length) ∨
        ∃ j < p.clause.length, o.inst = j + 1 ∧ o.pos = 0 := by
  rw [Interaction.mem_endpoints]
  constructor
  · rintro ⟨l, hl, ho⟩
    obtain ⟨j, hj, rfl⟩ := (mem_probeCapping_links p κ).1 hl
    rcases ho with rfl | rfl
    · exact Or.inl ⟨rfl, hj⟩
    · exact Or.inr ⟨j, hj, rfl, rfl⟩
  · obtain ⟨n, k⟩ := o
    rintro (⟨h0, hk⟩ | ⟨j, hj, h1, h2⟩)
    · simp only at h0 hk
      subst h0
      exact ⟨_, (mem_probeCapping_links p κ).2 ⟨k, hk, rfl⟩, Or.inl rfl⟩
    · simp only at h1 h2
      subst h1 h2
      exact ⟨_, (mem_probeCapping_links p κ).2 ⟨j, hj, rfl⟩, Or.inr rfl⟩

/-- **A capping by matching caps is accepted** (P3), on all symbols. -/
theorem accepted_probeCapping (hκ : CapsMatch p κ) :
    (colouredProbe K).Accepted (fun _ => True) (probeCapping p κ) where
  admissible :=
    { nonempty := List.cons_ne_nil _ _
      complementary := fun l hl => by
        obtain ⟨j, hj, rfl⟩ := (mem_probeCapping_links p κ).1 hl
        obtain ⟨b, hb⟩ := p.listOfLiterals_clause _ (List.getElem_mem hj)
        have hsym := hκ ⟨j, hj⟩ b (by rw [List.getElem?_eq_getElem hj, hb])
        refine ⟨mapLiteral (insideHead true) Colour.orig b,
          mapLiteral (contextHead true) Colour.orig
            ⟨(κ ⟨j, hj⟩).1.1.flip, (κ ⟨j, hj⟩).1.2, .var 0⟩, ?_, ?_, trivial, ?_, ?_,
          Term.var, fun _ => (AtOne.Term.mapSymbols Colour.orig b.arg).subst Term.var, rfl⟩
        · simp only [Interaction.literal, item_probeCapping_zero, List.getElem?_eq_getElem hj, hb]
          rfl
        · simp only [Interaction.literal, item_probeCapping_cap p κ hj]
          rfl
        · simp [mapLiteral, insideHead, contextHead]
        · simp [mapLiteral, insideHead, contextHead, hsym]
      disjoint := by
        simp only [Interaction.endpoints, probeCapping, List.flatMap_map]
        refine List.nodup_flatMap.2 ⟨fun j _ => by simp, ?_⟩
        refine List.nodup_range.imp fun {j j'} hne o h1 h2 => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
          simp only [Occurrence.mk.injEq] at h <;> omega
      connected := fun n hn => by
        rw [probeCapping_length] at hn
        cases n with
        | zero => exact .refl 0
        | succ j =>
          exact .tail (.refl 0) ⟨_, (mem_probeCapping_links p κ).2 ⟨j, by omega, rfl⟩,
            Or.inl ⟨rfl, rfl⟩⟩ }
  solvable := ⟨probeUnifier p, (principal_probeUnifier p κ).1⟩
  complete := fun o a ha _ => by
    rw [mem_probeCapping_endpoints]
    obtain ⟨σ, hσ⟩ := Programme.literal_values_of_labels ha
    have hx := Interaction.literal_eq_some.1 hσ
    obtain ⟨n, k⟩ := o
    cases n with
    | zero =>
      rw [item_probeCapping_zero] at hx
      refine Or.inl ⟨rfl, ?_⟩
      by_contra hk
      rw [List.getElem?_eq_none (by simp only at hk ⊢; omega)] at hx
      simp at hx
    | succ j =>
      by_cases hj : j < p.clause.length
      · rw [item_probeCapping_cap p κ hj] at hx
        match k, hx with
        | 0, _ => exact Or.inr ⟨j, hj, rfl, rfl⟩
        | 1, hx => simp [capClause, mapItem] at hx
        | k + 2, hx => simp [capClause] at hx
      · rw [item_probeCapping_succ_of_le p κ (by omega)] at hx
        simp at hx

/-- The occurrences no link of a capping joins: the marker of each cap. -/
theorem unlinked_probeCapping_perm :
    ((probeCapping p κ).unlinked (colouredProbe K).values).Perm
      ((List.finRange p.clause.length).map fun j : Fin p.clause.length =>
        (⟨(j : ℕ) + 1, 1⟩ : Occurrence)) := by
  refine (List.perm_ext_iff_of_nodup Interaction.unlinked_nodup ?_).2 fun o => ?_
  · exact (List.nodup_finRange _).map fun j j' h => Fin.ext (by
      simp only [Occurrence.mk.injEq] at h
      omega)
  · rw [Interaction.mem_unlinked, Interaction.mem_occurrences_iff, mem_probeCapping_endpoints]
    simp only [List.mem_map, List.mem_finRange, true_and]
    obtain ⟨n, k⟩ := o
    simp only [Occurrence.mk.injEq]
    cases n with
    | zero =>
      rw [item_probeCapping_zero]
      constructor
      · rintro ⟨⟨x, hx⟩, hn⟩
        exfalso
        have hk : ¬ k < p.clause.length := fun hk => hn (Or.inl ⟨rfl, hk⟩)
        rw [List.getElem?_eq_none (by omega)] at hx
        simp at hx
      · rintro ⟨j, h, -⟩
        omega
    | succ j =>
      constructor
      · rintro ⟨⟨x, hx⟩, hn⟩
        have hj : j < p.clause.length := by
          by_contra hj
          rw [item_probeCapping_succ_of_le p κ (by omega)] at hx
          simp at hx
        rw [item_probeCapping_cap p κ hj] at hx
        match k, hx with
        | 0, _ => exact absurd (Or.inr ⟨j, hj, rfl, rfl⟩) hn
        | 1, _ => exact ⟨⟨j, hj⟩, rfl, rfl⟩
        | k + 2, hx => simp [capClause] at hx
      · rintro ⟨j', h, rfl⟩
        have hjj : (j' : ℕ) = j := by omega
        have hj : j < p.clause.length := hjj ▸ j'.2
        refine ⟨⟨_, by rw [item_probeCapping_cap p κ hj]; rfl⟩, ?_⟩
        rintro (⟨h', -⟩ | ⟨j'', -, -, h'⟩) <;> omega

/-- The labelled item at the marker of the cap at `j`. -/
theorem labelledAt_probeCapping_marker (j : Fin p.clause.length) :
    (colouredProbe K).labelledAt (probeCapping p κ) ⟨(j : ℕ) + 1, 1⟩ =
      some (LabelledItem.self (.term (AtOne.Term.mapSymbols Colour.orig
        (marker (κ j).1.2 (κ j).1.1 (.var 0))))) := by
  show ((probeCapping p κ).instances[(j : ℕ) + 1]?).bind
    (fun i => ((colouredProbe K).clauses i)[1]?) = _
  rw [instances_probeCapping_succ p κ j.2, Option.bind_some,
    getElem?_clauses_colouredProbe_inl]
  exact congrArg some (LabelledItem.ext rfl rfl)

/-- The residual of a capping with a substitution: the marker of each cap, renamed by its
instance, with the substitution applied. -/
theorem residualWith_probeCapping_perm (μ : ℕ → Term (Colour Symbol)) :
    ((colouredProbe K).residualWith (probeCapping p κ) μ).Perm
      ((List.finRange p.clause.length).map fun j =>
        (LabelledItem.self (.term (AtOne.Term.mapSymbols Colour.orig
          (marker (κ j).1.2 (κ j).1.1 (.var 0))))).instantiate
            fun y => μ (slot ((j : ℕ) + 1) y)) := by
  refine ((unlinked_probeCapping_perm p κ).filterMap _).trans (List.Perm.of_eq ?_)
  rw [List.filterMap_map]
  refine (List.filterMap_congr rfl fun j _ => ?_).trans (congrFun List.filterMap_eq_map' _)
  simp only [Function.comp_apply, labelledAt_probeCapping_marker p κ j, Option.map_some]

/-- A substitution of the term of a coloured marker acts on its argument alone. -/
theorem mapSymbols_marker_subst {S' : Type*} (ψ : Symbol → S') (f : Symbol) (s : Sign)
    (t : Term Symbol) (ρ : ℕ → Term S') :
    (AtOne.Term.mapSymbols ψ (marker f s t)).subst ρ =
      (AtOne.Term.mapSymbols ψ (marker f s (.var 0))).subst
        fun _ => (AtOne.Term.mapSymbols ψ t).subst ρ := by
  cases s <;> rfl

/-- **The residual of a capping by matching caps** (P3): a variant of `M(K)` read over the
colours, for `K` the list of the pattern. -/
theorem residual_probeCapping_variant [DecidableEq Symbol] (hκ : CapsMatch p κ) :
    LabelledClause.Variant ((colouredProbe K).residual (probeCapping p κ))
      (origClause (markerClause p.clause)) := by
  obtain ⟨μ₀, hμ₀⟩ := Interaction.solvable_iff_unifier.1 (accepted_probeCapping p κ hκ).solvable
  have h₁ : LabelledClause.Variant ((colouredProbe K).residual (probeCapping p κ))
      ((colouredProbe K).residualWith (probeCapping p κ) (probeUnifier p)) := by
    unfold Programme.residual
    rw [hμ₀, Option.getD_some]
    exact residualWith_variant_of_principal (Interaction.unifier_principal hμ₀)
      (principal_probeUnifier p κ)
  have h₂ : (origClause (markerClause p.clause)).instantiate (fun y => .var (slot 0 y)) =
      (List.finRange p.clause.length).map fun j =>
        (LabelledItem.self (.term (AtOne.Term.mapSymbols Colour.orig
          (marker (κ j).1.2 (κ j).1.1 (.var 0))))).instantiate
            fun y => probeUnifier p (slot ((j : ℕ) + 1) y) := by
    apply List.ext_getElem (by simp [origClause, markerClause, LabelledClause.instantiate])
    intro i h₁ h₂
    have hi : i < p.clause.length := by simpa using h₂
    obtain ⟨b, hb⟩ := p.listOfLiterals_clause _ (List.getElem_mem hi)
    have hsym := hκ ⟨i, hi⟩ b (by rw [List.getElem?_eq_getElem hi, hb])
    simp only [origClause, markerClause, LabelledClause.instantiate, List.getElem_map,
      List.getElem_finRange, hb]
    refine LabelledItem.ext ?_ ?_
    · simp only [LabelledItem.instantiate_value, mapLabelled_value, markerItem, mapItem,
        LabelledItem.self, Item.subst, Item.term.injEq, Fin.cast_mk]
      rw [hsym]
      conv_lhs => rw [mapSymbols_marker_subst]
      conv_rhs => rw [mapSymbols_marker_subst]
      congr 1
      funext _
      have hcap := probeUnifier_cap p ⟨i, hi⟩
      simp only [hb, Item.arg] at hcap
      simp only [AtOne.Term.mapSymbols_var, Term.subst_var, hcap, Term.rename]
    · simp only [LabelledItem.instantiate_label, mapLabelled_label, markerItem, mapItem,
        LabelledItem.self, Fin.cast_mk, hsym]
  refine h₁.trans ((LabelledClause.Variant.of_perm ((residualWith_probeCapping_perm p κ _).trans
    (List.Perm.of_eq h₂.symm))).trans ?_)
  exact LabelledClause.variant_instantiate_rename (fun a b h => (slot_inj.1 h).2) _

/-- **The degree of a capping** (P3): the degree of the pattern and one for each cap. -/
theorem interactionDegree_probeCapping (nW : ContextIndex (probe K) → ℕ) (hnW : ∀ y, nW y = 1) :
    interactionDegree (Sum.elim nW Pattern.degree) (probeCapping p κ) =
      p.degree + p.clause.length := by
  simp [interactionDegree, probeCapping, List.map_ofFn, List.sum_ofFn, hnW]

/-- The links of a capping join instances. -/
theorem linksAtInstances_probeCapping : LinksAtInstances (probeCapping p κ) := by
  intro l hl
  obtain ⟨j, hj, rfl⟩ := (mem_probeCapping_links p κ).1 hl
  rw [probeCapping_length]
  exact ⟨Nat.succ_pos _, Nat.succ_lt_succ hj⟩

end Cappings

end Contraction
