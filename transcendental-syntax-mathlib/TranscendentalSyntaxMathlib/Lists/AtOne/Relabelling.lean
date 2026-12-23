import TranscendentalSyntaxMathlib.Lists.AtOne.Presentation
import TranscendentalSyntax.Ground.Relabel

/-!
# Relabelling at 1

Paper III at 964c2c6a, the paragraph on relabelling after Lemma 2.6 (LOG-006): a bijection `ρ`
of the set of symbols *relabels* a series by replacing the symbol `a` of each literal `a^±(t)`
with `ρ(a)`; terms, and the symbols inside them, are left alone. Relabelling keeps links,
equations, unifiers and isomorphisms of interactions, so `(ρσ)_{ρ(R)} = ρ(σ_R)`.

* **Relabelling** acts on the heads of literals only (the core's `GroundSemantics.relabelItem`),
  and commutes with renaming (`relabelItem_rename`). It is defined on configurations
  (`Configuration.relabel`), programmes (`Programme.relabel`) and series (`Series.relabel`,
  along a bijection `e`: the weight of `ρσ` at `D` is that of `σ` at `e⁻¹ D`). A programme
  relabelled presents the series relabelled (`Programme.series_relabel`).
* **Interactions are kept** (`Interaction` lemmas `literal_relabel`, `equations_relabel`,
  `unifier_relabel`, `resolvent_relabel`): an interaction over the relabelled lists has the
  relabelled literals at its occurrences, the same equations and unifier, and the relabelled
  resolvent. For an injective `ρ` it is accepted on `ρ(R)` exactly when it is accepted on `R`
  (`accepted_relabel_iff`).
* **Execution commutes with relabelling** (`Programme.execution_relabel`,
  `Series.execution_relabel`): `(ρσ)_{ρ(R)} = ρ(σ_R)`.
* **Heads, products and configurations without literals** (`Configuration.heads_relabel`,
  `Configuration.relabel_congr`, `Configuration.relabel_of_free`, `Configuration.relabel_mul`,
  through `Configuration.head_relabelItem`, `Configuration.listHeads_relabelClause` and
  `Configuration.varOf_relabelClause`): the heads of a relabelled configuration are its heads
  relabelled; the relabelling depends only on the symbols of the heads; a configuration without
  literals is fixed; and relabelling is multiplicative.
* **Relabelling series** (`Series.relabel_apply`, `Series.relabel_add`, `Series.relabel_zero`,
  `Series.relabel_sum`, `Series.relabel_relabel`, `Series.relabel_symm_relabel`,
  `Series.relabel_relabel_symm`): it is additive, and relabelling along `e` and then `e'` is
  relabelling along their composite. A relabelled series lies on the relabelled heads
  (`Series.relabelHeads`, `Series.LiesOn.relabel`); a relabelling that fixes the symbols of the
  heads of a series fixes it, and two that agree there relabel it alike (`Series.relabel_eq_self`,
  `Series.relabel_congr`); series without literals are fixed (`Series.relabel_of_isScalar`).
  The types of Paper III Section 5 use these facts (`Logic/Interpretations.lean`).

Core declarations used: `GroundSemantics.relabelItem`, `GroundSemantics.relabelClause`,
`GroundSemantics.relabel`, `GroundSemantics.relabelItem_subst`, `Interaction.item`,
`Interaction.literal`, `Interaction.argument`, `Interaction.equations`,
`Interaction.unifier_congr`, `Interaction.resolventWith`,
`Interaction.occurrences`, `Interaction.unlinked`. Package declarations used: `Configuration`,
`Variant`, `Configuration.ind`, `Configuration.heads`, `Configuration.heads_mk`, `listHeads`,
`Item.head`, `Configuration.Free`, `Configuration.free_iff_heads`, `Configuration.exists_apart`,
`Configuration.mk_mul_mk_of_apart`, `Apart`, `VarOf`, `Series.LiesOn`, `Series.NoLiteralOn`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax
open scoped ENNReal

universe u v

/-! ## Relabelling literals, items, lists and configurations -/

section Items

open GroundSemantics

variable {Symbol : Type v} (ρ : Symbol → Symbol)

/-- Relabel the symbol of a literal; its sign and argument stay. -/
def Literal.relabel (a : Literal Symbol) : Literal Symbol :=
  { a with symbol := ρ a.symbol }

theorem relabelItem_literal (a : Literal Symbol) :
    relabelItem ρ (.literal a) = .literal (Literal.relabel ρ a) :=
  rfl

theorem relabelItem_rename (f : ℕ → ℕ) (x : Item Symbol) :
    (relabelItem ρ x).rename f = relabelItem ρ (x.rename f) :=
  relabelItem_subst ρ _ x

theorem literal?_relabelItem (x : Item Symbol) :
    (relabelItem ρ x).literal? = x.literal?.map (Literal.relabel ρ) := by
  cases x <;> rfl

theorem relabelItem_relabelItem (ρ' : Symbol → Symbol) (x : Item Symbol) :
    relabelItem ρ' (relabelItem ρ x) = relabelItem (ρ' ∘ ρ) x := by
  cases x <;> rfl

theorem relabelItem_id (x : Item Symbol) : relabelItem id x = x := by
  cases x <;> rfl

variable {ρ}

theorem Literal.complementary_relabel_iff (hρ : Function.Injective ρ) {a b : Literal Symbol} :
    (Literal.relabel ρ a).Complementary (Literal.relabel ρ b) ↔ a.Complementary b :=
  ⟨fun ⟨hs, hf, h⟩ => ⟨hs, hρ hf, h⟩, fun ⟨hs, hf, h⟩ => ⟨hs, congrArg ρ hf, h⟩⟩

end Items

end Contraction.AtOne

namespace Contraction

open TranscendentalSyntax GroundSemantics

universe u

section Configurations

open AtOne

variable {Symbol : Type u}

theorem variant_relabelClause (ρ : Symbol → Symbol) {L L' : Clause Symbol} (h : Variant L L') :
    Variant (relabelClause ρ L) (relabelClause ρ L') := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, ?_⟩
  have hc : (Item.rename σ ∘ relabelItem ρ) = (relabelItem ρ ∘ Item.rename σ) :=
    funext fun x => relabelItem_rename ρ _ x
  rw [relabelClause, List.map_map, hc, ← List.map_map]
  exact hσ.map _

/-- Relabel a configuration: relabel the literals of its lists. -/
def Configuration.relabel (ρ : Symbol → Symbol) (E : Configuration Symbol) :
    Configuration Symbol :=
  Quotient.liftOn E (fun L => Configuration.mk (relabelClause ρ L))
    fun _ _ h => Configuration.mk_eq_mk.2 (variant_relabelClause ρ h)

@[simp] theorem Configuration.relabel_mk (ρ : Symbol → Symbol) (L : Clause Symbol) :
    (Configuration.mk L).relabel ρ = Configuration.mk (relabelClause ρ L) :=
  rfl

theorem Configuration.relabel_relabel (ρ ρ' : Symbol → Symbol) (E : Configuration Symbol) :
    (E.relabel ρ).relabel ρ' = E.relabel (ρ' ∘ ρ) := by
  induction E using Configuration.ind with
  | h L =>
    simp only [Configuration.relabel_mk, relabelClause, List.map_map]
    congr 2
    exact funext fun x => relabelItem_relabelItem ρ ρ' x

theorem Configuration.relabel_id (E : Configuration Symbol) : E.relabel id = E := by
  induction E using Configuration.ind with
  | h L =>
    rw [Configuration.relabel_mk]
    congr 1
    exact (List.map_congr_left fun x _ => relabelItem_id x).trans (List.map_id L)

/-- Relabelling along a bijection is a bijection of configurations. -/
theorem Configuration.relabel_symm_relabel (e : Symbol ≃ Symbol) (E : Configuration Symbol) :
    (E.relabel e).relabel e.symm = E := by
  rw [Configuration.relabel_relabel]
  convert Configuration.relabel_id E
  exact funext e.symm_apply_apply

theorem Configuration.relabel_relabel_symm (e : Symbol ≃ Symbol) (E : Configuration Symbol) :
    (E.relabel e.symm).relabel e = E := by
  rw [Configuration.relabel_relabel]
  convert Configuration.relabel_id E
  exact funext e.apply_symm_apply

theorem Configuration.relabel_eq_iff (e : Symbol ≃ Symbol) {E D : Configuration Symbol} :
    E.relabel e = D ↔ E = D.relabel e.symm :=
  ⟨fun h => by rw [← h, Configuration.relabel_symm_relabel],
    fun h => by rw [h, Configuration.relabel_relabel_symm]⟩

end Configurations

/-! ## Heads, products and configurations without literals -/

namespace Configuration

variable {Sym : Type u}

theorem head_relabelItem (ρ : Sym → Sym) (x : Item Sym) :
    Item.head (relabelItem ρ x) = (Item.head x).map fun p => (p.1, ρ p.2) := by
  cases x <;> rfl

theorem listHeads_relabelClause (ρ : Sym → Sym) (L : Clause Sym) :
    listHeads (relabelClause ρ L) = (fun p => (p.1, ρ p.2)) '' listHeads L := by
  ext p
  simp only [listHeads, relabelClause, List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hp⟩
    rw [head_relabelItem] at hp
    obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨p', ⟨x, hx, hp'⟩, rfl⟩
  · rintro ⟨p', ⟨x, hx, hp'⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [head_relabelItem, hp']; rfl⟩

/-- The heads of a relabelled configuration are its heads, relabelled. -/
theorem heads_relabel (ρ : Sym → Sym) (E : Configuration Sym) :
    (E.relabel ρ).heads = (fun p => (p.1, ρ p.2)) '' E.heads := by
  induction E using Configuration.ind with
  | h L => rw [relabel_mk, heads_mk, heads_mk, listHeads_relabelClause]

/-- A relabelling depends only on the symbols of the heads. -/
theorem relabel_congr {ρ ρ' : Sym → Sym} {E : Configuration Sym}
    (h : ∀ p ∈ E.heads, ρ p.2 = ρ' p.2) : E.relabel ρ = E.relabel ρ' := by
  induction E using Configuration.ind with
  | h L =>
    rw [relabel_mk, relabel_mk]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    cases x with
    | term t => rfl
    | literal a =>
      show Item.literal { a with symbol := ρ a.symbol } = Item.literal { a with symbol := ρ' a.symbol }
      rw [h (a.sign, a.symbol) (by rw [heads_mk]; exact ⟨_, hx, rfl⟩)]

/-- A configuration without literals is fixed by every relabelling. -/
theorem relabel_of_free {E : Configuration Sym} (h : E.Free Set.univ) (ρ : Sym → Sym) :
    E.relabel ρ = E := by
  have h' : E.relabel ρ = E.relabel id :=
    relabel_congr fun p hp => absurd (Set.mem_univ p.2) (free_iff_heads.1 h p hp)
  rw [h', relabel_id]

theorem varOf_relabelClause (ρ : Sym → Sym) {x : ℕ} {L : Clause Sym} :
    VarOf x (relabelClause ρ L) ↔ VarOf x L := by
  simp only [VarOf, relabelClause, List.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩
    exact ⟨y, hy, by cases y <;> exact hx⟩
  · rintro ⟨y, hy, hx⟩
    exact ⟨_, ⟨y, hy, rfl⟩, by cases y <;> exact hx⟩

/-- Relabelling is multiplicative. -/
theorem relabel_mul (ρ : Sym → Sym) (C D : Configuration Sym) :
    (C * D).relabel ρ = C.relabel ρ * D.relabel ρ := by
  induction C using Configuration.ind with | h L => ?_
  induction D using Configuration.ind with | h L' => ?_
  obtain ⟨L'', hL'', hap⟩ := exists_apart L' L
  have hap' : Apart (relabelClause ρ L) (relabelClause ρ L'') := fun x hx hx' =>
    hap x ((varOf_relabelClause ρ).1 hx) ((varOf_relabelClause ρ).1 hx')
  rw [← hL'', mk_mul_mk_of_apart hap, relabel_mk, relabel_mk, relabel_mk,
    mk_mul_mk_of_apart hap', relabelClause, List.map_append]
  rfl

end Configuration

end Contraction

namespace Contraction.AtOne

open TranscendentalSyntax
open scoped ENNReal

universe u v

/-- **Relabelling a series** along a bijection of the symbols: the weight of `ρσ` at `D` is that
of `σ` at `ρ⁻¹ D`. -/
def Series.relabel {Symbol : Type u} (e : Symbol ≃ Symbol) (σ : Series Symbol) :
    Series Symbol :=
  fun D => σ (D.relabel e.symm)

/-! ## Interactions over relabelled lists -/

namespace Interaction

open GroundSemantics

variable {Symbol : Type v} {ι : Type u} (ρ : Symbol → Symbol) {P : ι → Clause Symbol}
  (δ : Interaction ι)

theorem item_relabel (o : Occurrence) :
    δ.item (relabel ρ P) o = (δ.item P o).map (relabelItem ρ) := by
  simp only [TranscendentalSyntax.Interaction.item, relabel, relabelClause]
  cases δ.instances[o.inst]? <;> simp [List.getElem?_map]

theorem literal_relabel (o : Occurrence) :
    δ.literal (relabel ρ P) o =
      (δ.literal P o).map (Literal.relabel ρ) := by
  simp only [TranscendentalSyntax.Interaction.literal, item_relabel]
  cases δ.item P o with
  | none => rfl
  | some x => exact literal?_relabelItem ρ x

theorem argument_relabel (o : Occurrence) :
    δ.argument (relabel ρ P) o = δ.argument P o := by
  simp only [TranscendentalSyntax.Interaction.argument, literal_relabel, Option.map_map]
  rfl

theorem equations_relabel :
    δ.equations (relabel ρ P) = δ.equations P := by
  simp only [TranscendentalSyntax.Interaction.equations, argument_relabel]

theorem occurrences_relabel :
    δ.occurrences (relabel ρ P) = δ.occurrences P := by
  simp only [TranscendentalSyntax.Interaction.occurrences, relabel, relabelClause,
    List.length_map]

theorem unlinked_relabel :
    δ.unlinked (relabel ρ P) = δ.unlinked P := by
  simp only [TranscendentalSyntax.Interaction.unlinked, occurrences_relabel]

theorem unifier_relabel [DecidableEq Symbol] :
    δ.unifier (relabel ρ P) = δ.unifier P :=
  TranscendentalSyntax.Interaction.unifier_congr (equations_relabel ρ δ)

/-- The resolvent over the relabelled lists is the relabelled resolvent. -/
theorem resolvent_relabel [DecidableEq Symbol] :
    δ.resolvent (relabel ρ P) =
      relabelClause ρ (δ.resolvent P) := by
  simp only [TranscendentalSyntax.Interaction.resolvent,
    TranscendentalSyntax.Interaction.resolventWith, unifier_relabel, unlinked_relabel,
    item_relabel, relabelClause, List.map_filterMap]
  refine List.filterMap_congr rfl fun o _ => ?_
  cases δ.item P o with
  | none => rfl
  | some x =>
    simp only [Option.map_some]
    rw [relabelItem_rename, relabelItem_subst]

variable {ρ}

/-- For an injective relabelling, an interaction over the relabelled lists is accepted on
`ρ(R)` exactly when it is accepted on `R`. -/
theorem accepted_relabel_iff (hρ : Function.Injective ρ) {R : Set Symbol} :
    δ.Accepted (relabel ρ P) (· ∈ ρ '' R) .closed ↔
      δ.Accepted P (· ∈ R) .closed := by
  have hmem : ∀ a : Literal Symbol, (Literal.relabel ρ a).symbol ∈ ρ '' R ↔ a.symbol ∈ R :=
    fun a => hρ.mem_set_image
  constructor
  · intro h
    refine ⟨⟨h.admissible.nonempty, fun l hl => ?_, h.admissible.disjoint,
      h.admissible.connected⟩, by
        simpa [TranscendentalSyntax.Interaction.Solvable, equations_relabel] using h.solvable,
      fun o a ha hR => h.complete o (Literal.relabel ρ a)
        (by rw [literal_relabel, ha]; rfl) ((hmem a).2 hR)⟩
    obtain ⟨a', b', ha', hb', hR, hab⟩ := h.admissible.complementary l hl
    rw [literal_relabel] at ha' hb'
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ha'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hb'
    exact ⟨a, b, ha, hb, (hmem a).1 hR, (Literal.complementary_relabel_iff hρ).1 hab⟩
  · intro h
    refine ⟨⟨h.admissible.nonempty, fun l hl => ?_, h.admissible.disjoint,
      h.admissible.connected⟩, by
        simpa [TranscendentalSyntax.Interaction.Solvable, equations_relabel] using h.solvable,
      fun o a' ha' hR => ?_⟩
    · obtain ⟨a, b, ha, hb, hR, hab⟩ := h.admissible.complementary l hl
      exact ⟨Literal.relabel ρ a, Literal.relabel ρ b, by rw [literal_relabel, ha]; rfl,
        by rw [literal_relabel, hb]; rfl, (hmem a).2 hR,
        (Literal.complementary_relabel_iff hρ).2 hab⟩
    · rw [literal_relabel] at ha'
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ha'
      exact h.complete o a ha ((hmem a).1 hR)

end Interaction

/-! ## Execution commutes with relabelling -/

namespace Programme

variable {Symbol : Type u} {I : Type u}

/-- Relabel the lists of a programme; the weights stay. -/
def relabel (ρ : Symbol → Symbol) (P : Programme Symbol I) : Programme Symbol I :=
  ⟨GroundSemantics.relabel ρ P.clause, P.weight⟩

/-- A relabelled programme presents the relabelled series. -/
theorem series_relabel (e : Symbol ≃ Symbol) (P : Programme Symbol I) :
    (P.relabel e).series = P.series.relabel e := by
  funext D
  exact (Equiv.subtypeEquivRight fun i => by
    show Configuration.mk (GroundSemantics.relabelClause e (P.clause i)) = D ↔
      Configuration.mk (P.clause i) = D.relabel e.symm
    rw [← Configuration.relabel_mk, Configuration.relabel_eq_iff]).tsum_eq
    fun i => P.weight i.1

variable [DecidableEq Symbol]

/-- **Execution commutes with relabelling**, for programmes: `(ρP)_{ρ(R)} = ρ(P_R)`. -/
theorem execution_relabel (e : Symbol ≃ Symbol) (P : Programme Symbol I) (R : Set Symbol) :
    (P.relabel e).execution (e '' R) = (P.execution R).relabel e := by
  funext D
  let f : Execution P.clause (· ∈ R) .closed ≃
      Execution (P.relabel e).clause (· ∈ e '' R) .closed :=
    Quotient.congr (Equiv.subtypeEquivRight fun δ =>
      (Interaction.accepted_relabel_iff δ e.injective).symm) fun _ _ => Iff.rfl
  have hres : ∀ κ, (P.relabel e).residual (e '' R) (f κ) = (P.residual R κ).relabel e := by
    intro κ
    induction κ using Quotient.inductionOn with
    | h δ =>
      refine (residual_mk (P := P.relabel e)
        ((Interaction.accepted_relabel_iff δ.1 e.injective).2 δ.2)).trans ?_
      refine (congrArg Configuration.mk (Interaction.resolvent_relabel e δ.1)).trans ?_
      exact (congrArg (Configuration.relabel e) (residual_mk δ.2)).symm
  have hwt : ∀ κ, (P.relabel e).classWeight (e '' R) (f κ) = P.classWeight R κ := by
    intro κ
    induction κ using Quotient.inductionOn with
    | h δ =>
      exact (classWeight_mk (P := P.relabel e)
        ((Interaction.accepted_relabel_iff δ.1 e.injective).2 δ.2)).trans
          (classWeight_mk δ.2).symm
  let f' := f.subtypeEquiv (p := fun κ => P.residual R κ = D.relabel e.symm)
    (q := fun κ => (P.relabel e).residual (e '' R) κ = D) fun κ => by
      rw [hres, Configuration.relabel_eq_iff]
  calc (P.relabel e).execution (e '' R) D
      = ∑' κ : {κ // (P.relabel e).residual (e '' R) κ = D},
          (P.relabel e).classWeight (e '' R) κ := rfl
    _ = ∑' κ : {κ // P.residual R κ = D.relabel e.symm},
          (P.relabel e).classWeight (e '' R) (f' κ) :=
        (f'.tsum_eq fun κ => (P.relabel e).classWeight (e '' R) κ.1).symm
    _ = ∑' κ : {κ // P.residual R κ = D.relabel e.symm}, P.classWeight R κ :=
        tsum_congr fun κ => hwt κ.1
    _ = (P.execution R).relabel e D := rfl

end Programme

/-- **Execution commutes with relabelling** (Paper III at 964c2c6a, the paragraph on
relabelling after Lemma 2.6 (LOG-006)): `(ρσ)_{ρ(R)} = ρ(σ_R)` for a bijection `ρ` of the
symbols, acting on the heads of literals only. -/
theorem Series.execution_relabel {Symbol : Type u} [DecidableEq Symbol] (e : Symbol ≃ Symbol)
    (σ : Series Symbol) (R : Set Symbol) :
    (σ.relabel e).execution (e '' R) = (σ.execution R).relabel e := by
  have hp : (σ.programme.relabel e).Presents (σ.relabel e) := by
    rw [Programme.Presents, Programme.series_relabel, show σ.programme.series = σ from
      σ.programme_presents]
  rw [← hp.execution_eq, Programme.execution_relabel]
  rfl

/-! ## Relabelling series: sums, composition, heads and scalars -/

namespace Series

variable {Sym : Type u}

theorem relabel_apply (e : Sym ≃ Sym) (σ : Series Sym) (D : Configuration Sym) :
    σ.relabel e D = σ (D.relabel e.symm) :=
  rfl

theorem relabel_add (e : Sym ≃ Sym) (σ τ : Series Sym) :
    (σ + τ).relabel e = σ.relabel e + τ.relabel e :=
  rfl

theorem relabel_zero (e : Sym ≃ Sym) : (0 : Series Sym).relabel e = 0 :=
  rfl

theorem relabel_sum {ι : Type*} (e : Sym ≃ Sym) (b : Finset ι) (f : ι → Series Sym) :
    (∑ i ∈ b, f i).relabel e = ∑ i ∈ b, (f i).relabel e := by
  funext D
  simp only [relabel_apply, Finset.sum_apply]

theorem relabel_relabel (e e' : Sym ≃ Sym) (σ : Series Sym) :
    (σ.relabel e).relabel e' = σ.relabel (e.trans e') := by
  funext D
  rw [relabel_apply, relabel_apply, relabel_apply, Configuration.relabel_relabel]
  rfl

theorem relabel_symm_relabel (e : Sym ≃ Sym) (σ : Series Sym) :
    (σ.relabel e).relabel e.symm = σ := by
  funext D
  rw [relabel_apply, relabel_apply, Equiv.symm_symm, Configuration.relabel_symm_relabel]

theorem relabel_relabel_symm (e : Sym ≃ Sym) (σ : Series Sym) :
    (σ.relabel e.symm).relabel e = σ := by
  funext D
  rw [relabel_apply, relabel_apply, Equiv.symm_symm, Configuration.relabel_relabel_symm]

/-- The relabelled signed symbols. -/
def relabelHeads (e : Sym ≃ Sym) (H : Set (Sign × Sym)) : Set (Sign × Sym) :=
  (fun p => (p.1, e p.2)) '' H

/-- A relabelled series lies on the relabelled signed symbols. -/
theorem LiesOn.relabel {σ : Series Sym} {H : Set (Sign × Sym)} (h : σ.LiesOn H) (e : Sym ≃ Sym) :
    (σ.relabel e).LiesOn (relabelHeads e H) := by
  intro D hD
  have h' := h _ hD
  have hD' : D = (D.relabel e.symm).relabel e := (Configuration.relabel_symm_relabel e.symm D).symm
  rw [hD', Configuration.heads_relabel]
  exact Set.image_mono h'

/-- A relabelling fixes a series whose clauses have their heads on symbols that it fixes. -/
theorem relabel_eq_self {σ : Series Sym} {H : Set (Sign × Sym)} (h : σ.LiesOn H) {e : Sym ≃ Sym}
    (he : ∀ p ∈ H, e p.2 = p.2) : σ.relabel e = σ := by
  have hfix : ∀ {f : Sym ≃ Sym}, (∀ p ∈ H, f p.2 = p.2) → ∀ D, σ D ≠ 0 → D.relabel f = D := by
    intro f hf D hD
    rw [Configuration.relabel_congr (ρ' := id) fun p hp => hf p (h D hD hp),
      Configuration.relabel_id]
  have he' : ∀ p ∈ H, e.symm p.2 = p.2 := fun p hp => by
    conv_lhs => rw [← he p hp]
    exact e.symm_apply_apply _
  funext D
  rw [relabel_apply]
  by_cases hD : σ D = 0
  · rw [hD]
    by_contra hne
    have h1 := hfix he (D.relabel e.symm) hne
    rw [Configuration.relabel_relabel_symm] at h1
    rw [← h1] at hne
    exact hne hD
  · rw [hfix he' D hD]

/-- **A relabelling depends only on the symbols of the literals**: two bijections that agree on
the symbols of the heads relabel a series alike. -/
theorem relabel_congr {σ : Series Sym} {H : Set (Sign × Sym)} (h : σ.LiesOn H) {e e' : Sym ≃ Sym}
    (he : ∀ p ∈ H, e p.2 = e' p.2) : σ.relabel e = σ.relabel e' := by
  have h1 : σ.relabel (e.trans e'.symm) = σ :=
    relabel_eq_self h fun p hp => by
      show e'.symm (e p.2) = p.2
      rw [he p hp, Equiv.symm_apply_apply]
  calc σ.relabel e = ((σ.relabel (e.trans e'.symm)).relabel e') := by
        rw [relabel_relabel]
        congr 1
        ext a
        simp
    _ = σ.relabel e' := by rw [h1]

/-- **Scalars are fixed by relabelling**: a series without literals is its own relabelling. -/
theorem relabel_of_isScalar {σ : Series Sym} (h : σ.NoLiteralOn Set.univ) (e : Sym ≃ Sym) :
    σ.relabel e = σ :=
  relabel_eq_self (H := ∅) (fun E hE => fun p hp =>
    absurd (Set.mem_univ p.2) (Configuration.free_iff_heads.1 (h E hE) p hp))
    fun _ hp => hp.elim

end Series

end Contraction.AtOne
