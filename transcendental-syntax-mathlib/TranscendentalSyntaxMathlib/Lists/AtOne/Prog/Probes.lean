import TranscendentalSyntaxMathlib.Lists.AtOne.Identity
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.TransformWeights

/-!
# Probes and the realisation of the transform

Paper I (Structure) at main 53df42cb, Theorem 6.20 (STR-120), *Full abstraction for weights*: the
realisation by probes in the proof of its "only if".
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
`(f, (tag, t))`, the paper's `f(ε_s, t)` with `f` in place of nil (reading R1). -/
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

/-- The signs and symbols of the literals of a list. -/
def signsOf (K : Clause Symbol) : List (Sign × Symbol) :=
  K.filterMap Item.head

theorem mem_signsOf {K : Clause Symbol} {q : Sign × Symbol} :
    q ∈ signsOf K ↔ ∃ a : Literal Symbol, Item.literal a ∈ K ∧ (a.sign, a.symbol) = q := by
  simp only [signsOf, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hq⟩
    cases x with
    | term t => simp [Item.head] at hq
    | literal a => exact ⟨a, hx, Option.some.inj hq⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ha, rfl⟩

/-- The indices of the probe of `K`: the signs and symbols of the literals of `K`. -/
abbrev ProbeIndex (K : Clause Symbol) : Type u :=
  {q : Sign × Symbol // q ∈ signsOf K}

/-- **The probe** `W_K` (P1; Paper I, the proof of Theorem 6.20): the plain programme with the cap
of each sign and symbol of a literal of `K`. For `K` empty it has no clause, the paper's empty
programme up to the type of its indices (reading R2). -/
def probe (K : Clause Symbol) : Programme (ProbeIndex K) Symbol :=
  Programme.embed fun q => capClause q.1

theorem values_probe (K : Clause Symbol) (q : ProbeIndex K) :
    (probe K).values q = capClause q.1 :=
  congrFun (Programme.embed_values _) q

theorem labels_probe (K : Clause Symbol) (q : ProbeIndex K) :
    (probe K).labels q = capClause q.1 :=
  congrFun (Programme.embed_labels _) q

/-- **The probe of a list with no literal on `H` is free of `H`** (P1). -/
theorem probe_avoids {K : Clause Symbol} {H : Symbol → Prop}
    (hK : ∀ a : Literal Symbol, Item.literal a ∈ K → ¬ H a.symbol) : (probe K).Avoids H := by
  intro a ha
  obtain ⟨b, ⟨q, hb⟩, hab⟩ := Programme.requirement_embed.1 ha
  obtain ⟨c, hc, hcq⟩ := mem_signsOf.1 q.2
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

theorem markerLabelled_markerItem (a : Literal Symbol) : MarkerLabelled (markerItem (.literal a)) :=
  ⟨a.symbol, a.sign, rfl⟩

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

end Contraction
