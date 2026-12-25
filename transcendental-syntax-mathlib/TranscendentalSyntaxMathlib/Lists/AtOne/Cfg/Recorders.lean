import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Wires

/-!
# Recording literals in terms at 1

Paper III (Logic) at main 67ceca11, the proof of Theorem 8.29 (LOG-468), item (1),
`app-proofs-configurations.tex`: its probes put a recorder beside each literal of an input leaf,
so that the literals of a uniform point show in the composite. Here a recorder is a term
`(c, t)` with a code `c`, and the probe is the exponential of the gadget `[a^{-s}(y), (c, y)]` of
`Cfg/Wires.lean`: executing `a` beside it turns each literal `a^s(t)` into the term `(c, t)`,
weights kept, so the composite is the image of the series along that map of items.

* **Maps of items** (`ItemMap`, `Configuration.mapItems`): a map of items that commutes with
  the renamings of variables and adds no variable lifts to configurations; the lift keeps
  products and `[ ]` (`Configuration.mapItems_mul`, `Configuration.mapItems_one`) and composes
  (`Configuration.mapItems_mapItems`, `Configuration.mapItems_mapItems_mk`).
* **Recording and turning back** (`CfgRecorders.recordOn`, `CfgRecorders.unrecordOn`): recording
  the literals on `A` turns each `a^s(t)`, `a ∈ A`, into `(c a, t)`, and turning back the terms
  `(a, u)`, `a ∈ A`, into `a^{sg a}(u)` undoes it on each item that is no term `(a, u)` with
  `a ∈ A` and whose literal on `A`, if any, has the sign `sg` of its symbol
  (`CfgRecorders.unrecordItem_recordLiteral`). Turning back keeps the recorders of the codes
  outside `A`, and so their gadgets (`CfgRecorders.unrecordItem_recorder`,
  `CfgRecorders.mapItems_unrecordOn_gadget`), and turns those of the codes in `A` into literals
  (`CfgRecorders.unrecordItem_recorder_of_mem`). Recording removes the heads on `A` and keeps the
  others (`CfgRecorders.heads_mapItems_recordOn`).
* **One symbol** (`CfgSeries.expect_single_mul_exp_recorder`): `E_a[K · e^{[a^{-s}(y), (c, y)]}]`
  is `K` with each `a^s(t)` recorded, when the literals of `K` on `a` have the sign `s`; the
  recorder is a template of `CfgSeries.expect_ofFamily_mul_exp_gadget`.
* **Several symbols** (`CfgSeries.expect_single_mul_prod_exp_recorder`,
  `CfgSeries.expect_mul_prod_exp_recorder`): by (E1) and (E2), one symbol at a time, and for a
  series term by term: executing `A` beside the product of the probes of the symbols of `A` is
  the image of the series along recording (`CfgSeries.pushforward`), which keeps finite products
  (`CfgSeries.pushforward_prod`) and the configurations of nonzero weight
  (`CfgSeries.pushforward_apply_ne_zero`). A product of configurations of the weight `1` is a
  configuration of the weight `1` (`CfgSeries.prod_single_one`).

Core declarations used: `Item`, `Literal`, `Term`, `Item.rename`, `Item.subst`, `Item.vars`,
`Term.vars`. Package declarations used: `Variant`, `VarOf`, `Apart`, `Configuration.mk`,
`Configuration.mk_eq_mk`, `Configuration.ind`, `Configuration.exists_apart`,
`Configuration.mk_mul_mk_of_apart`, `Configuration.one_def`, `Configuration.ofMultiset`,
`Configuration.ofFamily`, `Configuration.heads`, `Configuration.heads_mk`, `listHeads`,
`Item.head`, `Configuration.Free`, `Configuration.free_iff_heads`, `Configuration.free_mul`,
`Configuration.free_one`, `IsLiteralOn` (from `Lists/ConfigurationAlgebra/` and
`Lists/AtOne/Series.lean`); `CfgSeries.pushforward`, `CfgSeries.pushforward_apply`,
`CfgSeries.pushforward_mul`, `CfgSeries.pushforward_one`, `CfgSeries.pushforward_single`,
`CfgSeries.pushforward_smul`, `CfgSeries.pushforward_tsum`, `CfgSeries.tsum_single`,
`CfgSeries.tsum_mul`, `CfgSeries.smul_mul'`, `CfgSeries.single_one_one`,
`CfgSeries.single_mul_single`, `CfgSeries.SupportedOn.prod`, `CfgSeries.SupportedOn.exp`,
`CfgSeries.supportedOn_single` (from `Lists/AtOne/Cfg/Product.lean`);
`CfgSeries.expect_expect`, `CfgSeries.expect_empty`, `CfgSeries.expect_tsum`,
`CfgSeries.expect_smul`, `CfgSeries.expect_mul_of_supportedOn` (from
`Lists/AtOne/Cfg/Expectation.lean`); `CfgWires.gadgetConfiguration`,
`CfgSeries.exists_literals_first`, `CfgSeries.expect_ofFamily_mul_exp_gadget` (from
`Lists/AtOne/Cfg/Wires.lean`).
-/

namespace Contraction

open TranscendentalSyntax

universe u v

/-! ## Maps of items and their lift to configurations -/

/-- **A map of items** that commutes with the renamings of variables and adds no variable, so
that it lifts to configurations (`Configuration.mapItems`). -/
structure ItemMap (S : Type u) where
  /-- The image of an item. -/
  toFun : Item S → Item S
  /-- The map commutes with the renamings of variables. -/
  rename_comm : ∀ (f : ℕ → ℕ) (x : Item S), toFun (x.rename f) = (toFun x).rename f
  /-- The variables of the image are variables of the item. -/
  vars_subset : ∀ (x : Item S), ∀ y ∈ (toFun x).vars, y ∈ x.vars

namespace ItemMap

variable {S : Type u} (F : ItemMap S)

/-- The images of variants are variants. -/
theorem variant_map {L L' : List (Item S)} (h : Variant L L') :
    Variant (L.map F.toFun) (L'.map F.toFun) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, ?_⟩
  have hc : (Item.rename σ ∘ F.toFun) = (F.toFun ∘ Item.rename σ) :=
    funext fun x => (F.rename_comm σ x).symm
  rw [List.map_map, hc, ← List.map_map]
  exact hσ.map _

/-- A variable of the image of a list is a variable of the list. -/
theorem varOf_map {x : ℕ} {L : List (Item S)} (h : VarOf x (L.map F.toFun)) : VarOf x L := by
  obtain ⟨e, he, hx⟩ := h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
  exact ⟨y, hy, F.vars_subset y x hx⟩

end ItemMap

namespace Configuration

variable {S : Type u}

/-- **The image of a configuration along a map of items**: the image of each item of a list of
it. -/
def mapItems (F : ItemMap S) (E : Configuration S) : Configuration S :=
  Quotient.liftOn E (fun L => mk (L.map F.toFun)) fun _ _ h => mk_eq_mk.2 (F.variant_map h)

@[simp] theorem mapItems_mk (F : ItemMap S) (L : List (Item S)) :
    (mk L).mapItems F = mk (L.map F.toFun) :=
  rfl

theorem mapItems_one (F : ItemMap S) : (1 : Configuration S).mapItems F = 1 :=
  rfl

/-- **The image keeps products.** -/
theorem mapItems_mul (F : ItemMap S) (C D : Configuration S) :
    (C * D).mapItems F = C.mapItems F * D.mapItems F := by
  induction C using Configuration.ind with | h L => ?_
  induction D using Configuration.ind with | h L' => ?_
  obtain ⟨L'', hL'', hap⟩ := exists_apart L' L
  have hap' : Apart (L.map F.toFun) (L''.map F.toFun) := fun x hx hx' =>
    hap x (F.varOf_map hx) (F.varOf_map hx')
  rw [← hL'', mk_mul_mk_of_apart hap, mapItems_mk, mapItems_mk, mapItems_mk,
    mk_mul_mk_of_apart hap', List.map_append]

/-- The images along two maps compose. -/
theorem mapItems_mapItems {F G H : ItemMap S} (h : ∀ x, F.toFun (G.toFun x) = H.toFun x)
    (E : Configuration S) : (E.mapItems G).mapItems F = E.mapItems H := by
  induction E using Configuration.ind with
  | h L =>
    rw [mapItems_mk, mapItems_mk, mapItems_mk, List.map_map]
    exact congrArg mk (List.map_congr_left fun x _ => h x)

/-- A map that fixes every item fixes every configuration. -/
theorem mapItems_eq_self {F : ItemMap S} (h : ∀ x, F.toFun x = x) (E : Configuration S) :
    E.mapItems F = E := by
  induction E using Configuration.ind with
  | h L =>
    rw [mapItems_mk]
    exact congrArg mk ((List.map_congr_left fun x _ => h x).trans (List.map_id L))

/-- Two maps whose composite fixes each item of a list fix its configuration. -/
theorem mapItems_mapItems_mk {F G : ItemMap S} {L : List (Item S)}
    (h : ∀ x ∈ L, F.toFun (G.toFun x) = x) : ((mk L).mapItems G).mapItems F = mk L := by
  rw [mapItems_mk, mapItems_mk, List.map_map]
  exact congrArg mk ((List.map_congr_left h).trans (List.map_id L))

theorem mapItems_ofMultiset (F : ItemMap S) (m : Multiset (Item S)) :
    (ofMultiset m).mapItems F = ofMultiset (m.map F.toFun) :=
  Quotient.inductionOn m fun _ => rfl

theorem mapItems_ofFamily {ι : Type*} [Fintype ι] (F : ItemMap S) (e : ι → Item S) :
    (ofFamily e).mapItems F = ofFamily (F.toFun ∘ e) := by
  rw [ofFamily, ofFamily, mapItems_ofMultiset, Multiset.map_map]

end Configuration

end Contraction

namespace Contraction.AtOne

open TranscendentalSyntax
open scoped ENNReal

universe u v

/-! ## Recorders -/

namespace CfgRecorders

variable {S : Type u}

/-- **The recorder** of the code `c` for the term `t`: the term `(c, t)`. -/
def recorder (c : S) (t : Term S) : Item S :=
  .term (.pair (.symbol c) t)

theorem not_isLiteralOn_recorder {A : Set S} (c : S) (t : Term S) :
    ¬IsLiteralOn A (recorder c t) :=
  fun h => h

theorem subst_recorder (c : S) (t : Term S) (θ : ℕ → Term S) :
    (recorder c t).subst θ = recorder c (t.subst θ) :=
  rfl

theorem vars_recorder (c : S) (t : Term S) : (recorder c t).vars = t.vars :=
  rfl

/-- The gadget of the recorder of `c` has the one head `(-s, a)`. -/
theorem heads_gadgetConfiguration_recorder (s : Sign) (a c : S) :
    (CfgWires.gadgetConfiguration s a (recorder c)).heads = {(s.flip, a)} := by
  rw [CfgWires.gadgetConfiguration, Configuration.heads_mk]
  ext p
  simp only [listHeads, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl | rfl, hx⟩
    · exact (Option.some.inj hx).symm
    · exact absurd hx (by simp [recorder, Item.head])
  · rintro rfl
    exact ⟨_, Or.inl rfl, rfl⟩

variable [DecidableEq S]

/-- **Recording the literals on `A`**, on an item: `a^s(t)`, for `a ∈ A`, becomes the recorder
`(c a, t)`; other items stay. -/
def recordLiteral (A : Finset S) (c : S → S) : Item S → Item S
  | .literal l => if l.symbol ∈ A then recorder (c l.symbol) l.arg else .literal l
  | .term t => .term t

/-- **Recording the literals on `A`**, as a map of items. -/
def recordOn (A : Finset S) (c : S → S) : ItemMap S where
  toFun := recordLiteral A c
  rename_comm f x := by
    cases x with
    | term t => rfl
    | literal l =>
      by_cases hl : l.symbol ∈ A
      · simp only [recordLiteral, Item.rename, Item.subst, Literal.subst_symbol, hl, ite_true]
        rfl
      · simp only [recordLiteral, Item.rename, Item.subst, Literal.subst_symbol, hl, ite_false]
  vars_subset x y hy := by
    cases x with
    | term t => exact hy
    | literal l =>
      by_cases hl : l.symbol ∈ A
      · simp only [recordLiteral, hl, ite_true, vars_recorder] at hy
        exact hy
      · simp only [recordLiteral, hl, ite_false] at hy
        exact hy

/-- **Turning back a recorder** on a term: `(a, u)`, for `a ∈ A`, becomes `a^{sg a}(u)`; other
terms stay. -/
def unrecordTerm (A : Finset S) (sg : S → Sign) : Term S → Item S
  | .pair (.symbol a) u => if a ∈ A then .literal ⟨sg a, a, u⟩ else .term (.pair (.symbol a) u)
  | .var x => .term (.var x)
  | .symbol a => .term (.symbol a)
  | .pair (.var x) u => .term (.pair (.var x) u)
  | .pair (.pair t₁ t₂) u => .term (.pair (.pair t₁ t₂) u)

/-- **Turning back the recorders on `A`**, on an item: literals stay. -/
def unrecordItem (A : Finset S) (sg : S → Sign) : Item S → Item S
  | .term t => unrecordTerm A sg t
  | .literal l => .literal l

theorem unrecordTerm_rename (A : Finset S) (sg : S → Sign) (f : ℕ → ℕ) :
    ∀ t : Term S, unrecordTerm A sg (t.subst fun y => .var (f y)) =
      (unrecordTerm A sg t).rename f
  | .var _ => rfl
  | .symbol _ => rfl
  | .pair (.var _) _ => rfl
  | .pair (.pair _ _) _ => rfl
  | .pair (.symbol a) u => by
    by_cases ha : a ∈ A
    · simp only [Term.subst_pair, Term.subst_symbol, unrecordTerm, ha, ite_true]
      rfl
    · simp only [Term.subst_pair, Term.subst_symbol, unrecordTerm, ha, ite_false]
      rfl

theorem vars_unrecordTerm (A : Finset S) (sg : S → Sign) :
    ∀ t : Term S, (unrecordTerm A sg t).vars = t.vars
  | .var _ => rfl
  | .symbol _ => rfl
  | .pair (.var _) _ => rfl
  | .pair (.pair _ _) _ => rfl
  | .pair (.symbol a) u => by
    by_cases ha : a ∈ A
    · simp only [unrecordTerm, ha, ite_true]
      rfl
    · simp only [unrecordTerm, ha, ite_false]
      rfl

/-- **Turning back the recorders on `A`**, as a map of items. -/
def unrecordOn (A : Finset S) (sg : S → Sign) : ItemMap S where
  toFun := unrecordItem A sg
  rename_comm f x := by
    cases x with
    | term t => exact unrecordTerm_rename A sg f t
    | literal l => rfl
  vars_subset x y hy := by
    cases x with
    | term t =>
      show y ∈ t.vars
      rw [← vars_unrecordTerm A sg t]
      exact hy
    | literal l => exact hy

/-- Turning back the recorders on `A` keeps a recorder whose code is not in `A`. -/
theorem unrecordItem_recorder {A : Finset S} {sg : S → Sign} {c : S} (hc : c ∉ A)
    (t : Term S) : unrecordItem A sg (recorder c t) = recorder c t :=
  ite_eq_right hc

/-- Turning back the recorders on `A` turns a recorder `(a, t)`, `a ∈ A`, into `a^{sg a}(t)`. -/
theorem unrecordItem_recorder_of_mem {A : Finset S} {sg : S → Sign} {a : S} (ha : a ∈ A)
    (t : Term S) : unrecordItem A sg (recorder a t) = .literal ⟨sg a, a, t⟩ :=
  ite_eq_left ha

/-- Turning back the recorders on `A` fixes the gadget of a recorder whose code is not in `A`. -/
theorem mapItems_unrecordOn_gadget {A : Finset S} {sg : S → Sign} {c : S} (hc : c ∉ A)
    (t : Sign) (a : S) :
    (CfgWires.gadgetConfiguration t a (recorder c)).mapItems (unrecordOn A sg) =
      CfgWires.gadgetConfiguration t a (recorder c) := by
  show Configuration.mk [.literal ⟨t.flip, a, .var 0⟩, unrecordItem A sg (recorder c (.var 0))] =
    CfgWires.gadgetConfiguration t a (recorder c)
  rw [unrecordItem_recorder hc]
  rfl

/-- Recording nothing changes nothing. -/
theorem recordLiteral_empty (c : S → S) (x : Item S) : recordLiteral ∅ c x = x := by
  cases x with
  | term t => rfl
  | literal l => exact ite_eq_right (Finset.notMem_empty _)

/-- Recording `a₀` and then `A` is recording `insert a₀ A`. -/
theorem recordLiteral_recordLiteral (a₀ : S) (A : Finset S) (c : S → S) (x : Item S) :
    recordLiteral A c (recordLiteral {a₀} c x) = recordLiteral (insert a₀ A) c x := by
  cases x with
  | term t => rfl
  | literal l =>
    by_cases h₀ : l.symbol = a₀
    · have h₁ : l.symbol ∈ ({a₀} : Finset S) := Finset.mem_singleton.2 h₀
      have h₂ : l.symbol ∈ insert a₀ A := Finset.mem_insert.2 (Or.inl h₀)
      simp only [recordLiteral, h₁, h₂, ite_true]
      rfl
    · have h₁ : l.symbol ∉ ({a₀} : Finset S) := fun h => h₀ (Finset.mem_singleton.1 h)
      have h₂ : l.symbol ∈ insert a₀ A ↔ l.symbol ∈ A := by
        rw [Finset.mem_insert]
        exact or_iff_right h₀
      simp only [recordLiteral, h₁, ite_false, h₂]

/-- **Turning back undoes recording** with the codes `id`, on an item that is no term `(a, u)`
with `a ∈ A` and whose literal on `A`, if it is one, has the sign `sg` of its symbol. -/
theorem unrecordItem_recordLiteral {A : Finset S} {sg : S → Sign} {x : Item S}
    (hterm : ∀ a u, x = .term (.pair (.symbol a) u) → a ∉ A)
    (hlit : ∀ l : Literal S, x = .literal l → l.symbol ∈ A → l.sign = sg l.symbol) :
    unrecordItem A sg (recordLiteral A id x) = x := by
  cases x with
  | term t =>
    show unrecordTerm A sg t = .term t
    match t, hterm with
    | .var _, _ => rfl
    | .symbol _, _ => rfl
    | .pair (.var _) _, _ => rfl
    | .pair (.pair _ _) _, _ => rfl
    | .pair (.symbol a) u, hterm => exact ite_eq_right (hterm a u rfl)
  | literal l =>
    by_cases hl : l.symbol ∈ A
    · have hs := hlit l rfl hl
      simp only [recordLiteral, hl, ite_true, recorder, unrecordItem, unrecordTerm, id]
      rw [← hs]
    · simp only [recordLiteral, hl, ite_false, unrecordItem]

/-- **Recording removes the heads on `A`** and keeps the others. -/
theorem heads_mapItems_recordOn (A : Finset S) (c : S → S) (E : Configuration S) :
    (E.mapItems (recordOn A c)).heads = {p | p ∈ E.heads ∧ p.2 ∉ A} := by
  induction E using Configuration.ind with
  | h L =>
    rw [Configuration.mapItems_mk, Configuration.heads_mk, Configuration.heads_mk]
    ext p
    simp only [listHeads, List.mem_map, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hp⟩
      cases x with
      | term t => exact absurd hp (by simp [recordOn, recordLiteral, Item.head])
      | literal l =>
        by_cases hl : l.symbol ∈ A
        · exact absurd hp (by simp [recordOn, recordLiteral, hl, recorder, Item.head])
        · have hp' : (l.sign, l.symbol) = p := by
            simpa [recordOn, recordLiteral, hl, Item.head] using hp
          subst hp'
          exact ⟨⟨_, hx, rfl⟩, hl⟩
    · rintro ⟨⟨x, hx, hp⟩, hpA⟩
      refine ⟨x, ⟨x, hx, ?_⟩, hp⟩
      cases x with
      | term t => rfl
      | literal l =>
        have hl : l.symbol = p.2 := by
          simp only [Item.head, Option.some.injEq] at hp
          rw [← hp]
        exact ite_eq_right (hl ▸ hpA)

end CfgRecorders

/-! ## Executing beside the probes -/

namespace CfgSeries

variable {S : Type u} {S' : Type v}

/-- **Images keep finite products**, along a map of configurations that keeps products and
`[ ]`. -/
theorem pushforward_prod {F : Configuration S → Configuration S'}
    (hF : ∀ E E', F (E * E') = F E * F E') (h1 : F 1 = 1) {ι : Type*} (s : Finset ι)
    (f : ι → CfgSeries S) : pushforward F (∏ i ∈ s, f i) = ∏ i ∈ s, pushforward F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, pushforward_one h1]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, pushforward_mul hF, ih]

/-- The image of a configuration of nonzero weight has nonzero weight in the image. -/
theorem pushforward_apply_ne_zero (F : Configuration S → Configuration S') {σ : CfgSeries S}
    {K : Configuration S} (hK : σ K ≠ 0) : pushforward F σ (F K) ≠ 0 := by
  rw [pushforward_apply]
  exact ((pos_iff_ne_zero.2 hK).trans_le
    (le_tsum (fun E : {E // F E = F K} => σ E) ⟨K, rfl⟩)).ne'

/-- A finite product of configurations of the weight `1` is their product, of the weight `1`. -/
theorem prod_single_one {ι : Type*} (s : Finset ι) (K : ι → Configuration S) :
    ∏ i ∈ s, single (K i) 1 = single (∏ i ∈ s, K i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, single_one_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ih, single_mul_single, mul_one]

variable [DecidableEq S]

/-- **One symbol**: executing `a` beside the probe `e^{[a^{-s}(y), (c a, y)]}` records the
literals of a configuration on `a`, when they have the sign `s`. -/
theorem expect_single_mul_exp_recorder (s : Sign) (a : S) (c : S → S) (K : Configuration S)
    (hK : ∀ s', (s', a) ∈ K.heads → s' = s) :
    expect {a} (single K 1 *
        exp (single (CfgWires.gadgetConfiguration s a (CfgRecorders.recorder (c a))) 1)) =
      single (K.mapItems (CfgRecorders.recordOn {a} c)) 1 := by
  obtain ⟨k, p, t, g, hKe, hg⟩ := exists_literals_first K hK
  rw [← hKe, expect_ofFamily_mul_exp_gadget (fun u => CfgRecorders.not_isLiteralOn_recorder _ u)
    (fun u θ => CfgRecorders.subst_recorder _ u θ) (fun u => CfgRecorders.vars_recorder _ u) s t
    g hg, Configuration.mapItems_ofFamily]
  congr 2
  funext y
  rcases y with i | q
  · show CfgRecorders.recorder (c a) (t i) =
      if a ∈ ({a} : Finset S) then CfgRecorders.recorder (c a) (t i) else _
    rw [ite_eq_left (Finset.mem_singleton_self a)]
  · show g q = CfgRecorders.recordLiteral {a} c (g q)
    have hq := hg q
    generalize g q = x at hq ⊢
    cases x with
    | term u => rfl
    | literal l =>
      have hl : l.symbol ∉ ({a} : Finset S) := fun h => hq (Finset.mem_singleton.1 h)
      exact (ite_eq_right hl).symm

/-- **Several symbols**: executing the symbols of `A` beside the product of their probes
`e^{[a^{-sg a}(y), (c a, y)]}` records the literals of a configuration on `A`, when those on each
`a` have the sign `sg a`; by (E1) and (E2), one symbol at a time. -/
theorem expect_single_mul_prod_exp_recorder (sg : S → Sign) (c : S → S) (A : Finset S) :
    ∀ K : Configuration S, (∀ a ∈ A, ∀ s', (s', a) ∈ K.heads → s' = sg a) →
      expect ↑A (single K 1 * ∏ a ∈ A,
          exp (single (CfgWires.gadgetConfiguration (sg a) a (CfgRecorders.recorder (c a))) 1)) =
        single (K.mapItems (CfgRecorders.recordOn A c)) 1 := by
  induction A using Finset.induction_on with
  | empty =>
    intro K _
    rw [Finset.coe_empty, Finset.prod_empty, mul_one, expect_empty,
      Configuration.mapItems_eq_self (CfgRecorders.recordLiteral_empty c)]
  | insert a₀ A ha₀ ih =>
    intro K hK
    set P := ∏ a ∈ A,
      exp (single (CfgWires.gadgetConfiguration (sg a) a (CfgRecorders.recorder (c a))) 1)
    have hfree : ∀ K K' : Configuration S, K.Free {a₀} → K'.Free {a₀} →
        (K * K').Free {a₀} := fun K K' hK hK' => Configuration.free_mul.2 ⟨hK, hK'⟩
    have hP : P.SupportedOn (Configuration.Free {a₀}) := by
      refine SupportedOn.prod hfree (Configuration.free_one _) A fun a ha => ?_
      refine SupportedOn.exp hfree (Configuration.free_one _) (supportedOn_single ?_ 1)
      rw [Configuration.free_iff_heads]
      intro p hp hpa
      rw [CfgRecorders.heads_gadgetConfiguration_recorder, Set.mem_singleton_iff] at hp
      rw [Set.mem_singleton_iff] at hpa
      subst hp
      exact ha₀ (hpa ▸ ha)
    have hK₁ : ∀ a ∈ A, ∀ s', (s', a) ∈ (K.mapItems (CfgRecorders.recordOn {a₀} c)).heads →
        s' = sg a := by
      intro a ha s' hs'
      rw [CfgRecorders.heads_mapItems_recordOn] at hs'
      exact hK a (Finset.mem_insert_of_mem ha) s' hs'.1
    rw [Finset.prod_insert ha₀, Finset.coe_insert, Set.insert_eq, ← expect_expect,
      show single K 1 * (exp (single (CfgWires.gadgetConfiguration (sg a₀) a₀
          (CfgRecorders.recorder (c a₀))) 1) * P) =
        P * (single K 1 * exp (single (CfgWires.gadgetConfiguration (sg a₀) a₀
          (CfgRecorders.recorder (c a₀))) 1)) by ring,
      expect_mul_of_supportedOn hP,
      expect_single_mul_exp_recorder (sg a₀) a₀ c K (hK a₀ (Finset.mem_insert_self a₀ A)),
      mul_comm, ih _ hK₁,
      Configuration.mapItems_mapItems (H := CfgRecorders.recordOn (insert a₀ A) c)
        (CfgRecorders.recordLiteral_recordLiteral a₀ A c)]

/-- **Executing beside the probes records a series**: executing the symbols of `A` beside the
product of their probes `e^{[a^{-sg a}(y), (c a, y)]}` gives the image of the series along
recording, when the literals of its configurations of nonzero weight on each `a ∈ A` have the
sign `sg a`; term by term. -/
theorem expect_mul_prod_exp_recorder (sg : S → Sign) (c : S → S) (A : Finset S)
    (σ : CfgSeries S) (hσ : ∀ K, σ K ≠ 0 → ∀ a ∈ A, ∀ s', (s', a) ∈ K.heads → s' = sg a) :
    expect ↑A (σ * ∏ a ∈ A,
        exp (single (CfgWires.gadgetConfiguration (sg a) a (CfgRecorders.recorder (c a))) 1)) =
      pushforward (Configuration.mapItems (CfgRecorders.recordOn A c)) σ := by
  conv_lhs => rw [← tsum_single σ]
  conv_rhs => rw [← tsum_single σ]
  rw [tsum_mul, expect_tsum, pushforward_tsum]
  refine tsum_congr fun K => ?_
  rw [smul_mul', expect_smul, pushforward_smul, pushforward_single]
  by_cases hK : σ K = 0
  · rw [hK, zero_smul, zero_smul]
  · rw [expect_single_mul_prod_exp_recorder sg c A K (hσ K hK)]

end CfgSeries

end Contraction.AtOne
