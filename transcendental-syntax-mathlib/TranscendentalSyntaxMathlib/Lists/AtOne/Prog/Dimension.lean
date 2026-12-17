import TranscendentalSyntaxMathlib.ExecutionRules.Scalars
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Calculus
import TranscendentalSyntax.Execution.Covers
import Mathlib.Analysis.PSeries

/-!
# The dimension of an interface

Paper III (Logic) at main bf83d994, Lemma 2.13(5) (LOG-013): in the category of the series at 1,
`dim R = ∞ · ∅` for an interface `R` other than `I`, and `dim I = 0`; with the computation of
Example 2.9 (LOG-009), *Evaluation after coevaluation*, on which it rests.

**The dimension.** The rules of execution give `dim R = |R| · loop`, where the loop is the
scalar that executing a cycle of two wires leaves (`Prog.dim_series`, by independent parts). In
the category of the series at 1 the loop is `∞ · ∅`, the empty configuration with the weight `∞`
(`CalculusProg.loop_series`). So `dim R = ∞ · ∅` when `R` has a port
(`CalculusProg.dim_series_of_nonempty`), and `dim R = 0` when it has none
(`CalculusProg.dim_series_of_isEmpty`), `I` included.

**The loop** (`SortedSeries.execution_cycleProgramme`). The two wires `[u⁻(y), v⁺(y)]` and
`[v⁻(y), u⁺(y)]`, each of weight `1`, form a programme that presents the cycle
(`SortedSeries.cycleProgramme_presents`). An accepted interaction links every literal on the
executed symbols, and the wires have no other items, so every class has the empty residual
(`SortedSeries.residual_cycle`). The two wires linked on `u` and on `v` form an accepted
interaction (`SortedSeries.cycleInteraction_accepted`) whose link on `u` is not a bridge
(`SortedSeries.cycleInteraction_not_isBridge`); so, by the core's covers along that link, for
every `d ≥ 1` the `d`-fold cover is accepted
(`SortedSeries.cover_accepted`), and covers of different degrees are different classes
(`SortedSeries.coverClass_injective`). The class of the `d`-fold cover has the weight `1` and at
most `2d` automorphisms, as many as its instances (`Contraction.InstanceIso.autCard_le_length`,
from the core's free action, `Interaction.Iso.toFun_eq_self_of_fixes`); so it weighs at least
`1/(2d)` (`SortedSeries.inv_le_classWeight_coverClass`), and the weights add up to `∞`
(`tsum_inv_two_mul_succ`, the harmonic series).

**Not here.** Example 2.9 says more: the covers are all the classes, and the `d`-fold cover has
exactly `d` automorphisms, its rotations, so it weighs `1/d`. Only the lower bound is proved, which
gives the value `∞`.

Core declarations used: `Clause`, `Item.literal`, `Literal`, `Sign`, `Term.var`, `slot`,
`Interaction`, `Interaction.Reaches`, `Interaction.Admissible`, `Interaction.Accepted`,
`Interaction.equations`, `Interaction.resolventWith`, `Interaction.item_eq_some`,
`Interaction.literal_eq_some`, `Interaction.mem_unlinked_iff`, `Interaction.IsBridge`,
`Interaction.not_isBridge_of_parallel`, `Interaction.cover`, `Interaction.cover_length`,
`Interaction.Accepted.cover`, `Interaction.cover_not_isomorphic`,
`Interaction.Iso.toFun_eq_self_of_fixes`, `Execution`, `Execution.mk`, `Execution.rep`,
`Execution.rep_accepted`, `Execution.mk_eq_mk_iff`. Package declarations used: from
`Lists/Execution/Weighted/`, `InstanceIso`, `InstanceIso.autCard`, `InstanceIso.toIso`,
`InstanceIso.toIso_toFun_of_lt`, `linksAtInstances_of_admissible`, `interactionWeight`,
`groupoidWeight`; from `Lists/ConfigurationAlgebra/`, `Configuration.mk`, `Configuration.one_def`;
from `Lists/AtOne/`, `Programme`, `Programme.Presents.execution_eq`, `Programme.execution_apply`,
`Programme.residual`, `Programme.classWeight`, `Programme.classWeight_mk`, `Series.single`,
`Series.single_apply_ne_zero_iff`, `Series.emptyConfiguration`; from `Lists/AtOne/Prog/`,
`Series.pushforward_single`, `Series.sum_single_apply`, `Configuration.mapSymbols_mk`,
`Configuration.sorted_mk`, `SortedSeries`, `mem_sortedSubmonoid`, `SortedSeries.mapHeads`,
`SortedSeries.mapHeads_val`, `SortedSeries.mapHeads_injective`, `SortedSeries.execute`,
`SortedSeries.execute_val`, `SortedSeries.executionRules`, `CalculusProg`; from
`ExecutionRules/`, `Prog.unit`, `Prog.cycle`, `Prog.loop`, `Prog.relabel_loop`, `Prog.dim`,
`Prog.dim_series`.
-/

namespace Contraction

namespace InstanceIso

variable {ι : Type*}

/-- **An admissible interaction has at most as many automorphisms as instances.** An automorphism
that fixes one instance fixes every instance (the core's `Interaction.Iso.toFun_eq_self_of_fixes`),
so an automorphism is determined by the image of the first instance. -/
theorem autCard_le_length {Symbol : Type*} {P : ι → TranscendentalSyntax.Clause Symbol}
    {A : Symbol → Prop} {δ : TranscendentalSyntax.Interaction ι} (hδ : δ.Admissible P A) :
    autCard δ ≤ δ.instances.length := by
  have h0 : 0 < δ.instances.length := List.length_pos_iff.2 hδ.nonempty
  have hl := linksAtInstances_of_admissible hδ
  let F : InstanceIso δ δ → Fin δ.instances.length := fun f => f.toEquiv ⟨0, h0⟩
  have hF : Function.Injective F := by
    intro f g hfg
    have hk0 : ((f.trans g.symm).toIso hl hl).toFun 0 = 0 := by
      rw [toIso_toFun_of_lt _ hl hl h0]
      show ((g.toEquiv.symm (f.toEquiv ⟨0, h0⟩) : Fin _) : ℕ) = 0
      rw [show f.toEquiv ⟨0, h0⟩ = g.toEquiv ⟨0, h0⟩ from hfg, Equiv.symm_apply_apply]
    refine ext (Equiv.ext fun n => ?_)
    have h := TranscendentalSyntax.Interaction.Iso.toFun_eq_self_of_fixes hδ
      ((f.trans g.symm).toIso hl hl) h0 hk0 n n.2
    rw [toIso_toFun_of_lt _ hl hl n.2] at h
    have h' : g.toEquiv.symm (f.toEquiv n) = n := Fin.ext h
    calc f.toEquiv n = g.toEquiv (g.toEquiv.symm (f.toEquiv n)) :=
          (Equiv.apply_symm_apply _ _).symm
      _ = g.toEquiv n := by rw [h']
  calc autCard δ = Nat.card (InstanceIso δ δ) := rfl
    _ ≤ Nat.card (Fin δ.instances.length) := Nat.card_le_card_of_injective F hF
    _ = δ.instances.length := Nat.card_eq_fintype_card.trans (Fintype.card_fin _)

end InstanceIso

end Contraction

namespace Contraction.AtOne

open TranscendentalSyntax
open Contraction.Logic
open scoped ENNReal

universe u

/-- The harmonic series, halved, diverges: `∑ 1/(2(n + 1)) = ∞`. -/
theorem tsum_inv_two_mul_succ : ∑' n : ℕ, (2 * ((n : ℝ≥0∞) + 1))⁻¹ = ⊤ := by
  by_contra h
  have hs := ENNReal.summable_toReal h
  have : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) := by
    refine (hs.mul_left 2).congr fun n => ?_
    rw [ENNReal.toReal_inv, ENNReal.toReal_mul]
    simp only [ENNReal.toReal_ofNat]
    rw [show ((n : ℝ≥0∞) + 1) = ((n + 1 : ℕ) : ℝ≥0∞) by push_cast; rfl, ENNReal.toReal_natCast]
    field_simp
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 this)

namespace SortedSeries

variable {Γ : Type u}

/-! ## The cycle of two wires -/

/-- The two clauses of the cycle of two wires on the symbols `u = inl ()` and `v = inr ()`:
`[u⁻(y), v⁺(y)]` at `false` and `[v⁻(y), u⁺(y)]` at `true`. -/
def cycleClause : Bool → Clause ((PUnit.{u + 1} ⊕ PUnit.{u + 1}) ⊕ Γ)
  | false => [.literal ⟨.neg, Sum.inl (Sum.inl PUnit.unit), .var 0⟩,
      .literal ⟨.pos, Sum.inl (Sum.inr PUnit.unit), .var 0⟩]
  | true => [.literal ⟨.neg, Sum.inl (Sum.inr PUnit.unit), .var 0⟩,
      .literal ⟨.pos, Sum.inl (Sum.inl PUnit.unit), .var 0⟩]

/-- The programme of the two wires of the cycle, each of weight `1`. -/
def cycleProgramme (Γ : Type u) : Programme ((PUnit.{u + 1} ⊕ PUnit.{u + 1}) ⊕ Γ) Bool where
  clause := cycleClause
  weight _ := 1

/-- The programme of the two wires presents the cycle of the rules of execution. -/
theorem cycleProgramme_presents :
    (cycleProgramme Γ).Presents (Prog.cycle (Series := SortedSeries Γ) .pos).1 := by
  funext E
  show (∑' i : {i // Configuration.mk (cycleClause (Γ := Γ) i) = E}, (1 : ℝ≥0∞)) = _
  rw [← Series.sum_single_apply (fun b => Configuration.mk (cycleClause (Γ := Γ) b)) E,
    Fintype.sum_bool, add_comm]
  rfl

/-- The symbols of the cycle, all executed. -/
abbrev cycleSymbols (Γ : Type u) : Set ((PUnit.{u + 1} ⊕ PUnit.{u + 1}) ⊕ Γ) :=
  Sum.inl '' Set.univ

/-- The two wires linked on `v` and on `u`: the cycle of the two wires. -/
def cycleInteraction : Interaction Bool :=
  ⟨[false, true], [(⟨0, 1⟩, ⟨1, 0⟩), (⟨1, 1⟩, ⟨0, 0⟩)]⟩

theorem cycleInteraction_connected :
    ∀ n < cycleInteraction.instances.length, cycleInteraction.Reaches 0 n := by
  intro n hn
  have hn : n < 2 := hn
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · exact .refl 0
  · exact .single ⟨(⟨0, 1⟩, ⟨1, 0⟩), by simp [cycleInteraction], Or.inl ⟨rfl, rfl⟩⟩

/-- The cycle of the two wires is accepted on the symbols of the cycle. -/
theorem cycleInteraction_accepted :
    cycleInteraction.Accepted (cycleProgramme Γ).clause (· ∈ cycleSymbols Γ) .closed where
  admissible :=
    { nonempty := List.cons_ne_nil _ _
      complementary := by
        intro l hl
        simp only [cycleInteraction, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact ⟨⟨.pos, Sum.inl (Sum.inr PUnit.unit), .var 0⟩,
            ⟨.neg, Sum.inl (Sum.inr PUnit.unit), .var 0⟩, rfl, rfl,
            ⟨_, Set.mem_univ _, rfl⟩, by simp, rfl, Term.var, Term.var, rfl⟩
        · exact ⟨⟨.pos, Sum.inl (Sum.inl PUnit.unit), .var 0⟩,
            ⟨.neg, Sum.inl (Sum.inl PUnit.unit), .var 0⟩, rfl, rfl,
            ⟨_, Set.mem_univ _, rfl⟩, by simp, rfl, Term.var, Term.var, rfl⟩
      disjoint := by decide
      connected := cycleInteraction_connected }
  solvable := by
    refine ⟨fun _ => .var 0, fun e he => ?_⟩
    have heq : cycleInteraction.equations (cycleProgramme Γ).clause =
        [(.var (slot 0 0), .var (slot 1 0)), (.var (slot 1 0), .var (slot 0 0))] := rfl
    rw [heq] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  complete := by
    rintro ⟨n, p⟩ a ho -
    obtain ⟨i, hi, hp⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ho)
    have hn : n < 2 := (List.getElem?_eq_some_iff.1 hi).1
    have hp' : p < 2 := by
      have := (List.getElem?_eq_some_iff.1 hp).1
      cases i <;> exact this
    interval_cases n <;> interval_cases p <;> decide

/-- Its link on `u` is not a bridge: the link on `v` joins the same two instances. -/
theorem cycleInteraction_not_isBridge : ¬ cycleInteraction.IsBridge (⟨1, 1⟩, ⟨0, 0⟩) :=
  Interaction.not_isBridge_of_parallel cycleInteraction_connected (l' := (⟨0, 1⟩, ⟨1, 0⟩))
    (by simp [cycleInteraction]) (by decide) (Or.inr ⟨rfl, rfl⟩)

/-- **The `d`-fold cover** of the cycle of the two wires, with `d` instances of each wire, is
accepted for `d ≥ 1` (the core's `Interaction.Accepted.cover`). -/
theorem cover_accepted {d : ℕ} (hd : 0 < d) :
    (cycleInteraction.cover (⟨1, 1⟩, ⟨0, 0⟩) d).Accepted (cycleProgramme Γ).clause
      (· ∈ cycleSymbols Γ) .closed :=
  cycleInteraction_accepted.cover (by simp [cycleInteraction]) cycleInteraction_not_isBridge hd

/-- The class of the `(d + 1)`-fold cover of the cycle of the two wires. -/
noncomputable def coverClass (d : ℕ) :
    Execution (cycleProgramme Γ).clause (· ∈ cycleSymbols Γ) .closed :=
  Execution.mk _ _ _ (cycleInteraction.cover (⟨1, 1⟩, ⟨0, 0⟩) (d + 1)) (cover_accepted d.succ_pos)

/-- Covers of different degrees are different classes (the core's
`Interaction.cover_not_isomorphic`). -/
theorem coverClass_injective : Function.Injective (coverClass (Γ := Γ)) := by
  intro d d' h
  by_contra hne
  exact Interaction.cover_not_isomorphic (δ := cycleInteraction) (l₀ := (⟨1, 1⟩, ⟨0, 0⟩))
    (by decide) (fun h' => hne (by omega)) ((Execution.mk_eq_mk_iff _ _).1 h)

/-- The class of the `(d + 1)`-fold cover weighs at least `1/(2(d + 1))`: its weight is `1`,
and it has at most `2(d + 1)` automorphisms, as many as instances. -/
theorem inv_le_classWeight_coverClass (d : ℕ) :
    (2 * ((d : ℝ≥0∞) + 1))⁻¹ ≤
      (cycleProgramme Γ).classWeight (cycleSymbols Γ) (coverClass d) := by
  rw [coverClass, Programme.classWeight_mk, groupoidWeight, interactionWeight]
  have hw : ((cycleInteraction.cover (⟨1, 1⟩, ⟨0, 0⟩) (d + 1)).instances.map
      (cycleProgramme Γ).weight).prod = 1 := by
    simp [cycleProgramme]
  rw [hw, one_div]
  apply ENNReal.inv_le_inv.2
  have h := InstanceIso.autCard_le_length (cover_accepted (Γ := Γ) d.succ_pos).admissible
  rw [Interaction.cover_length] at h
  have h' : (InstanceIso.autCard (cycleInteraction.cover (⟨1, 1⟩, ⟨0, 0⟩) (d + 1)) : ℝ≥0∞) ≤
      ((2 * (d + 1) : ℕ) : ℝ≥0∞) := Nat.cast_le.2 h
  simpa using h'

variable [DecidableEq ((PUnit.{u + 1} ⊕ PUnit.{u + 1}) ⊕ Γ)]

/-- **Every residual of the cycle is empty**: an accepted interaction links every literal on
the symbols of the cycle, and the wires have no other items. -/
theorem residual_cycle
    (κ : Execution (cycleProgramme Γ).clause (· ∈ cycleSymbols Γ) .closed) :
    (cycleProgramme Γ).residual (cycleSymbols Γ) κ = 1 := by
  have h := Execution.rep_accepted _ _ _ κ
  have hu : (Execution.rep _ _ _ κ).unlinked (cycleProgramme Γ).clause = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun o ho => by
      obtain ⟨⟨x, hx⟩, hn⟩ := Interaction.mem_unlinked_iff.1 ho
      obtain ⟨i, -, hk⟩ := Interaction.item_eq_some.1 hx
      have hmem := List.mem_of_getElem? hk
      have : ∃ a, x = .literal a ∧ a.symbol ∈ cycleSymbols Γ := by
        cases i <;> simp only [cycleProgramme, cycleClause, List.mem_cons, List.not_mem_nil,
          or_false] at hmem <;> rcases hmem with rfl | rfl <;>
          exact ⟨_, rfl, ⟨_, Set.mem_univ _, rfl⟩⟩
      obtain ⟨a, rfl, ha⟩ := this
      exact hn (h.complete o a (Interaction.literal_eq_some.2 hx) ha)
  show Configuration.mk (Interaction.resolventWith _ _ _) = 1
  rw [Interaction.resolventWith, hu]
  rfl

/-- **The execution of the cycle** (Paper III at main bf83d994, Example 2.9 (LOG-009)): the
weight `∞` at the empty configuration and `0` elsewhere. Every class has the empty residual, and
the covers of the cycle give infinitely many classes, of weights at least `1/(2d)`. -/
theorem execution_cycleProgramme :
    (cycleProgramme Γ).execution (cycleSymbols Γ) = Series.single 1 ⊤ := by
  funext D
  rw [Programme.execution_apply]
  by_cases hD : D = 1
  · subst hD
    rw [show Series.single (1 : Configuration ((PUnit.{u + 1} ⊕ PUnit.{u + 1}) ⊕ Γ)) ⊤ 1 = ⊤ by
      simp [Series.single]]
    refine top_le_iff.1 ?_
    rw [← tsum_inv_two_mul_succ]
    let g : ℕ → {κ // (cycleProgramme Γ).residual (cycleSymbols Γ) κ = 1} :=
      fun d => ⟨coverClass d, residual_cycle _⟩
    have hg : Function.Injective g := fun d d' h => coverClass_injective (congrArg Subtype.val h)
    exact (tsum_le_tsum fun d => inv_le_classWeight_coverClass d).trans
      (tsum_comp_le_tsum_of_injective hg fun κ =>
        (cycleProgramme Γ).classWeight (cycleSymbols Γ) κ.1)
  · have : IsEmpty {κ // (cycleProgramme Γ).residual (cycleSymbols Γ) κ = D} :=
      ⟨fun κ => hD (κ.2.symm.trans (residual_cycle κ.1))⟩
    rw [tsum_empty]
    simp [Series.single, hD]

omit [DecidableEq ((PUnit.{u + 1} ⊕ PUnit.{u + 1}) ⊕ Γ)] in
/-- Executing the cycle of the rules of execution on both its symbols leaves the empty
configuration with the weight `∞`. -/
theorem execute_univ_cycle_val :
    (execute Set.univ (Prog.cycle (Series := SortedSeries Γ) .pos)).1 = Series.single 1 ⊤ := by
  classical
  rw [execute_val]
  exact ((cycleProgramme_presents (Γ := Γ)).execution_eq _).symm.trans execution_cycleProgramme

/-- The empty configuration with the weight `∞`, Paper III's `∞ · ∅`, as a sorted series. -/
noncomputable def infiniteEmpty (Γ α : Type u) : SortedSeries Γ α :=
  ⟨Series.single 1 ⊤, mem_sortedSubmonoid.2 fun D hD => by
    rw [(Series.single_apply_ne_zero_iff ENNReal.top_ne_zero).1 hD, Configuration.one_def,
      Configuration.sorted_mk]
    intro x hx
    cases hx⟩

omit [DecidableEq ((PUnit.{u + 1} ⊕ PUnit.{u + 1}) ⊕ Γ)] in
theorem infiniteEmpty_val (α : Type u) :
    (infiniteEmpty Γ α).1 = (⊤ : ℝ≥0∞) • Series.emptyConfiguration := by
  funext D
  by_cases hD : D = 1 <;> simp [infiniteEmpty, Series.single, Series.emptyConfiguration, hD]

omit [DecidableEq ((PUnit.{u + 1} ⊕ PUnit.{u + 1}) ⊕ Γ)] in
theorem mapHeads_infiniteEmpty {α β : Type u} (f : α → β) :
    mapHeads f (infiniteEmpty Γ α) = infiniteEmpty Γ β := by
  apply Subtype.ext
  rw [mapHeads_val]
  show Series.pushforward _ (Series.single 1 ⊤) = Series.single 1 ⊤
  rw [Series.pushforward_single, Configuration.one_def, Configuration.mapSymbols_mk]
  rfl

end SortedSeries

namespace CalculusProg

variable {Γ : Type u}

/-- **The loop** of the category of the series at 1, the scalar that executing a cycle of two
wires leaves, is `∞ · ∅`. -/
theorem loop_series :
    (Prog.loop : (Prog.unit : CalculusProg Γ) ⟶ Prog.unit).series =
      SortedSeries.infiniteEmpty Γ _ := by
  apply SortedSeries.mapHeads_injective
    (Function.Embedding.ofIsEmpty
      (α := (Prog.unit : CalculusProg Γ).ports ⊕ (Prog.unit : CalculusProg Γ).ports)
      (β := PUnit.{u + 1} ⊕ PUnit.{u + 1})).injective
  rw [SortedSeries.mapHeads_infiniteEmpty]
  refine (Prog.relabel_loop (Series := SortedSeries Γ)).trans ?_
  exact Subtype.ext SortedSeries.execute_univ_cycle_val

/-- **The dimension of an interface with a port** (Paper III at main bf83d994, Lemma 2.13(5)
(LOG-013), and Example 2.9 (LOG-009)): `dim R = ∞ · ∅`. -/
theorem dim_series_of_nonempty (R : CalculusProg Γ) [Nonempty R.ports] :
    (Prog.dim R).series.1 = (⊤ : ℝ≥0∞) • Series.emptyConfiguration := by
  rw [Prog.dim_series, AddSubmonoidClass.coe_nsmul, loop_series, SortedSeries.infiniteEmpty_val]
  funext D
  have hc : (Fintype.card R.ports : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  by_cases hD : D = 1 <;>
    simp [Series.emptyConfiguration, Series.single, hD, nsmul_eq_mul, ENNReal.mul_top hc]

/-- **The dimension of an interface without ports** (Paper III at main bf83d994, Lemma 2.13(5)
(LOG-013), `dim I = 0`): `0`. -/
theorem dim_series_of_isEmpty (R : CalculusProg Γ) [IsEmpty R.ports] :
    (Prog.dim R).series = 0 := by
  rw [Prog.dim_series, Fintype.card_eq_zero, zero_smul]

end CalculusProg

end Contraction.AtOne
