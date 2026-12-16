import TranscendentalSyntaxMathlib.Logic.AtOne.Presentation
import TranscendentalSyntax.Execution.GroundRelabel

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

Core declarations used: `GroundSemantics.relabelItem`, `GroundSemantics.relabelClause`,
`GroundSemantics.relabel`, `GroundSemantics.relabelItem_subst`, `Interaction.item`,
`Interaction.literal`, `Interaction.argument`, `Interaction.equations`,
`Interaction.unifier_congr`, `Interaction.resolventWith`,
`Interaction.occurrences`, `Interaction.unlinked`. Package declarations used: `Configuration`,
`Variant`.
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
  refine List.filterMap_congr fun o _ => ?_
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

end Contraction.AtOne
