import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Configuration

/-!
# Maps and filters of items and their lift to configurations

A map from the items over the symbols `S` to the items over `S'` that commutes with the
renamings of variables and adds no variable (`ItemMap`) lifts to configurations: the image of a
configuration is the configuration of the images of the items of a list of it
(`Configuration.mapItems`). Likewise a predicate on items that the renamings keep gives the
configuration of the items that satisfy it (`Configuration.filterItems`).

* **Products** (`Configuration.mapItems_mul`, `Configuration.mapItems_one`): the lift keeps
  products and `[ ]`, since the images of lists without common variables have none.
* **Multisets and families** (`Configuration.mapItems_ofMultiset`,
  `Configuration.mapItems_ofFamily`): the image of the configuration of a multiset or a family of
  items is that of the images of the items.
* **Composites** (`Configuration.mapItems_mapItems`, `Configuration.mapItems_mapItems_mk`,
  `Configuration.mapItems_eq_self`): the lifts compose, and a map that fixes every item fixes
  every configuration.
* **Filters** (`Configuration.filterItems_mul`, `Configuration.filterItems_one`,
  `Configuration.filterItems_ofMultiset`, `Configuration.filterItems_filterItems`,
  `Configuration.filterItems_congr`, `Configuration.filterItems_of_forall`): a filter keeps
  products and `[ ]`, two filters compose into the filter along the conjunction, and a filter
  depends only on which items satisfy its predicate.

The recording of literals in terms of the proof of Theorem 8.29(1) of Paper III (Logic) at main
67ceca11 is such a map (`Lists/AtOne/Cfg/Recorders.lean`), and deleting the literals on a set of
symbols (`Configuration.deleteOn`, `Lists/AtOne/Cfg/LiteralTests.lean`) such a filter.
`Configuration.relabel` (`Lists/AtOne/Relabelling.lean`) and `Configuration.record`
(`Lists/AtOne/Logic/Records.lean`) map the items over one set of symbols to items over the same
set, and `Configuration.mapSymbols` (`Lists/AtOne/Prog/Symbols.lean`) to items over another; they
are defined apart.

Core declarations used: `Item`, `Item.rename`, `Item.vars`. Package declarations used:
`Variant`, `VarOf`, `Apart`, `Configuration`, `Configuration.mk`, `Configuration.mk_eq_mk`,
`Configuration.ind`, `Configuration.exists_apart`, `Configuration.mk_mul_mk_of_apart`,
`Configuration.ofMultiset`, `Configuration.ofFamily` (from `Configuration.lean`).
-/

namespace Contraction

open TranscendentalSyntax

universe u v w

/-- **A map of items** from the items over `S` to those over `S'` that commutes with the
renamings of variables and adds no variable, so that it lifts to configurations
(`Configuration.mapItems`). -/
structure ItemMap (S : Type u) (S' : Type v) where
  /-- The image of an item. -/
  toFun : Item S → Item S'
  /-- The map commutes with the renamings of variables. -/
  rename_comm : ∀ (f : ℕ → ℕ) (x : Item S), toFun (x.rename f) = (toFun x).rename f
  /-- The variables of the image are variables of the item. -/
  vars_subset : ∀ (x : Item S), ∀ y ∈ (toFun x).vars, y ∈ x.vars

namespace ItemMap

variable {S : Type u} {S' : Type v} (F : ItemMap S S')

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

variable {S : Type u} {S' : Type v} {S'' : Type w}

/-- **The image of a configuration along a map of items**: the image of each item of a list of
it. -/
def mapItems (F : ItemMap S S') (E : Configuration S) : Configuration S' :=
  Quotient.liftOn E (fun L => mk (L.map F.toFun)) fun _ _ h => mk_eq_mk.2 (F.variant_map h)

/-- The image of the configuration of a list is that of the images of its items. -/
@[simp] theorem mapItems_mk (F : ItemMap S S') (L : List (Item S)) :
    (mk L).mapItems F = mk (L.map F.toFun) :=
  rfl

/-- The image of `[ ]` is `[ ]`. -/
theorem mapItems_one (F : ItemMap S S') : (1 : Configuration S).mapItems F = 1 :=
  rfl

/-- **The image keeps products.** -/
theorem mapItems_mul (F : ItemMap S S') (C D : Configuration S) :
    (C * D).mapItems F = C.mapItems F * D.mapItems F := by
  induction C using Configuration.ind with | h L => ?_
  induction D using Configuration.ind with | h L' => ?_
  obtain ⟨L'', hL'', hap⟩ := exists_apart L' L
  have hap' : Apart (L.map F.toFun) (L''.map F.toFun) := fun x hx hx' =>
    hap x (F.varOf_map hx) (F.varOf_map hx')
  rw [← hL'', mk_mul_mk_of_apart hap, mapItems_mk, mapItems_mk, mapItems_mk,
    mk_mul_mk_of_apart hap', List.map_append]

/-- The images along two maps compose. -/
theorem mapItems_mapItems {F : ItemMap S' S''} {G : ItemMap S S'} {H : ItemMap S S''}
    (h : ∀ x, F.toFun (G.toFun x) = H.toFun x) (E : Configuration S) :
    (E.mapItems G).mapItems F = E.mapItems H := by
  induction E using Configuration.ind with
  | h L =>
    rw [mapItems_mk, mapItems_mk, mapItems_mk, List.map_map]
    exact congrArg mk (List.map_congr_left fun x _ => h x)

/-- A map that fixes every item fixes every configuration. -/
theorem mapItems_eq_self {F : ItemMap S S} (h : ∀ x, F.toFun x = x) (E : Configuration S) :
    E.mapItems F = E := by
  induction E using Configuration.ind with
  | h L =>
    rw [mapItems_mk]
    exact congrArg mk ((List.map_congr_left fun x _ => h x).trans (List.map_id L))

/-- Two maps whose composite fixes each item of a list fix its configuration. -/
theorem mapItems_mapItems_mk {F : ItemMap S' S} {G : ItemMap S S'} {L : List (Item S)}
    (h : ∀ x ∈ L, F.toFun (G.toFun x) = x) : ((mk L).mapItems G).mapItems F = mk L := by
  rw [mapItems_mk, mapItems_mk, List.map_map]
  exact congrArg mk ((List.map_congr_left h).trans (List.map_id L))

/-- The image of the configuration of a multiset is that of the images of its items. -/
theorem mapItems_ofMultiset (F : ItemMap S S') (m : Multiset (Item S)) :
    (ofMultiset m).mapItems F = ofMultiset (m.map F.toFun) :=
  Quotient.inductionOn m fun _ => rfl

/-- The image of the configuration of a family is that of the family of the images. -/
theorem mapItems_ofFamily {ι : Type*} [Fintype ι] (F : ItemMap S S') (e : ι → Item S) :
    (ofFamily e).mapItems F = ofFamily (F.toFun ∘ e) := by
  rw [ofFamily, ofFamily, mapItems_ofMultiset, Multiset.map_map]

/-! ## Filters of items -/

section Filters

variable (p : Item S → Prop) [DecidablePred p]

/-- The items of variants that satisfy `p` are variants, for a predicate `p` that the renamings
of variables keep. -/
theorem variant_filter (hp : ∀ (f : ℕ → ℕ) (x : Item S), p (x.rename f) ↔ p x)
    {L L' : List (Item S)} (h : Variant L L') :
    Variant (L.filter fun x => decide (p x)) (L'.filter fun x => decide (p x)) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, ?_⟩
  have hc : ((fun x => decide (p x)) ∘ Item.rename σ) = fun x => decide (p x) :=
    funext fun x => decide_eq_decide.2 (hp σ x)
  rw [show (L.filter fun x => decide (p x)).map (Item.rename σ) =
      (L.map (Item.rename σ)).filter fun x => decide (p x) by rw [List.filter_map, hc]]
  exact hσ.filter _

/-- **The items of a configuration that satisfy `p`**, for a predicate `p` on items that the
renamings of variables keep: those of a list of it. -/
def filterItems (hp : ∀ (f : ℕ → ℕ) (x : Item S), p (x.rename f) ↔ p x)
    (E : Configuration S) : Configuration S :=
  Quotient.liftOn E (fun L => mk (L.filter fun x => decide (p x))) fun _ _ h =>
    mk_eq_mk.2 (variant_filter p hp h)

variable {p}

/-- The filter of the configuration of a list is that of the items of the list. -/
@[simp] theorem filterItems_mk (hp : ∀ (f : ℕ → ℕ) (x : Item S), p (x.rename f) ↔ p x)
    (L : List (Item S)) : (mk L).filterItems p hp = mk (L.filter fun x => decide (p x)) :=
  rfl

/-- The filter of `[ ]` is `[ ]`. -/
theorem filterItems_one (hp : ∀ (f : ℕ → ℕ) (x : Item S), p (x.rename f) ↔ p x) :
    (1 : Configuration S).filterItems p hp = 1 :=
  rfl

/-- **The filter keeps products**, since the items of lists without common variables have
none. -/
theorem filterItems_mul (hp : ∀ (f : ℕ → ℕ) (x : Item S), p (x.rename f) ↔ p x)
    (C D : Configuration S) :
    (C * D).filterItems p hp = C.filterItems p hp * D.filterItems p hp := by
  induction C using Configuration.ind with | h L => ?_
  induction D using Configuration.ind with | h L' => ?_
  obtain ⟨L'', hL'', hap⟩ := exists_apart L' L
  have hap' : Apart (L.filter fun x => decide (p x)) (L''.filter fun x => decide (p x)) :=
    fun x ⟨e, he, hx⟩ ⟨e', he', hx'⟩ =>
      hap x ⟨e, (List.mem_filter.1 he).1, hx⟩ ⟨e', (List.mem_filter.1 he').1, hx'⟩
  rw [← hL'', mk_mul_mk_of_apart hap, filterItems_mk, filterItems_mk, filterItems_mk,
    mk_mul_mk_of_apart hap', List.filter_append]

/-- The filter of the configuration of a multiset is that of the items of the multiset. -/
theorem filterItems_ofMultiset (hp : ∀ (f : ℕ → ℕ) (x : Item S), p (x.rename f) ↔ p x)
    (m : Multiset (Item S)) : (ofMultiset m).filterItems p hp = ofMultiset (m.filter p) :=
  Quotient.inductionOn m fun _ => rfl

/-- A filter that keeps every item keeps every configuration. -/
theorem filterItems_of_forall (hp : ∀ (f : ℕ → ℕ) (x : Item S), p (x.rename f) ↔ p x)
    (h : ∀ x, p x) (E : Configuration S) : E.filterItems p hp = E := by
  induction E using Configuration.ind with
  | h L => rw [filterItems_mk, List.filter_eq_self.2 fun x _ => decide_eq_true (h x)]

/-- Filters along equivalent predicates agree. -/
theorem filterItems_congr {p' : Item S → Prop} [DecidablePred p']
    (hp : ∀ (f : ℕ → ℕ) (x : Item S), p (x.rename f) ↔ p x)
    (hp' : ∀ (f : ℕ → ℕ) (x : Item S), p' (x.rename f) ↔ p' x) (h : ∀ x, p x ↔ p' x)
    (E : Configuration S) : E.filterItems p hp = E.filterItems p' hp' := by
  induction E using Configuration.ind with
  | h L =>
    rw [filterItems_mk, filterItems_mk]
    exact congrArg mk (List.filter_congr fun x _ => decide_eq_decide.2 (h x))

/-- **Two filters compose** into the filter along the conjunction. -/
theorem filterItems_filterItems {p' : Item S → Prop} [DecidablePred p']
    (hp : ∀ (f : ℕ → ℕ) (x : Item S), p (x.rename f) ↔ p x)
    (hp' : ∀ (f : ℕ → ℕ) (x : Item S), p' (x.rename f) ↔ p' x) (E : Configuration S) :
    (E.filterItems p hp).filterItems p' hp' =
      E.filterItems (fun x => p x ∧ p' x) fun f x => and_congr (hp f x) (hp' f x) := by
  induction E using Configuration.ind with
  | h L =>
    rw [filterItems_mk, filterItems_mk, filterItems_mk, List.filter_filter]
    exact congrArg mk (List.filter_congr fun x _ => by rw [Bool.decide_and, Bool.and_comm])

end Filters

end Configuration

end Contraction
