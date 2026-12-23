import TranscendentalSyntaxMathlib.Lists.AtOne.Completeness
import TranscendentalSyntaxMathlib.Lists.AtOne.Presentation
import TranscendentalSyntaxMathlib.Lists.AtOne.Support
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Adequacy
import TranscendentalSyntax.Staging.Labelled.Coherence

/-!
# Staging at 1

Paper III at 964c2c6a, Lemma 2.6 (LOG-006), rule (X2) at 1, *staging*: `σ_∅ = σ`, and
`(σ_R + τ)_S = (σ + τ)_{R ∪ S}` when `τ` has no literal on `R`. The proof works in `[0, ∞]`
directly: it is the first paper's weighted hiding adequacy (the package's
`TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Adequacy`, the first paper's Theorem 6.27) for core programmes that
require every literal (`TranscendentalSyntaxMathlib.Lists.AtOne.Completeness`), read on
configurations.

* **No symbol** (`Programme.execution_empty`, `Series.execution_empty`). On no symbol an
  accepted interaction has no link, so it is a single instance (the core's
  `TranscendentalSyntax.Programme.single`); its only automorphism is the identity
  (`autCard_single`) and its resolvent is a variant of its list (`resolvent_single_variant`). So
  `P_∅` is the series that `P` presents, and `σ_∅ = σ`.
* **Symbols without literals** (`Programme.execution_congr`,
  `Programme.execution_union_of_listFree`, `Series.execution_union_of_noLiteralOn`). Two sets
  that accept the same interactions give the same execution; if no list has a literal on `R`,
  the sets `R ∪ S` and `S` accept the same interactions. So `σ_{R ∪ S} = σ_S` when `σ` has no
  literal on `R`.
* **Core programmes that require every literal** (`valuesProgramme`,
  `execution_valuesProgramme`): the execution of the values of such a core programme, with
  weights, is the sum over its classes, through the bijection `executionEquiv`.
* **Hiding on configurations** (`tsum_resolvent_union_hide`): the package's
  `weightedExecution_union_hide` with configurations of resolvents in place of labelled
  residuals, by the same proof: the fibres of the core's
  `TranscendentalSyntax.Programme.expansionClass` weigh what their image weighs
  (`tsum_groupoidWeight_fibre`), and keep resolvents up to variants (the core's
  `TranscendentalSyntax.Programme.resolvent_expansionClass`).
* **Staging** (`Series.execution_staging`). Take `X` the programme of `σ` that requires every
  literal (`Series.closedObject`) and `W` the clauses of `τ` with the requirement that their
  literals present (`Series.clauseObject`), which avoids `R` when `τ` has no literal on `R`
  (`Series.clauseObject_avoids`). The values of `W ⊎ Hide_R(X)` with the hidden weights present
  `τ + σ_R` (`Series.series_hidden`), and those of `W ⊎ X` present `τ + σ`. Both unions require
  every literal, so by (X1), the reading above and the hiding on configurations, `(σ_R + τ)` and
  `(σ + τ)` execute alike on `R ∪ S`; and `σ_R + τ` has no literal on `R`, so its execution on
  `R ∪ S` is that on `S`.
* **The condition is needed** (`Series.staging_iff`): staging holds for every `σ` and `S`
  exactly when `τ` has no literal on `R`. At `σ = 0` and `S = ∅` it reads `0_R + τ = τ_R`, and
  `τ_R` has no literal on `R` (`Series.execution_noLiteralOn`).

Core declarations used: `TranscendentalSyntax.Programme.single`,
`TranscendentalSyntax.Programme.eq_of_reaches`,
`TranscendentalSyntax.Programme.eq_of_isomorphic_single`,
`TranscendentalSyntax.Programme.residual_single_variant`, `TranscendentalSyntax.Programme.embed`,
`TranscendentalSyntax.Programme.requirement_embed`, `TranscendentalSyntax.Programme.union`,
`TranscendentalSyntax.Programme.hide`, `TranscendentalSyntax.Programme.expansionClass`,
`TranscendentalSyntax.Programme.expansionClass_surjective`,
`TranscendentalSyntax.Programme.resolvent_expansionClass`, `ProgrammeExecution.resolvent_mk`,
`ProgrammeExecution.residual_values`. Package declarations used: `tsum_groupoidWeight_fibre`,
`hiddenWeight`, `groupoidWeight_rep_mk`, `InstanceIso.autCard`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax
open scoped ENNReal

universe u u' v

/-! ## Executions on sets that accept the same interactions -/

section Congr

variable {Symbol : Type v} {ι : Type u}

/-- Under closure, two predicates on symbols that agree on the literals of an interaction accept
it alike. -/
theorem accepted_congr_closed {P : ι → Clause Symbol} {A A' : Symbol → Prop} {δ : Interaction ι}
    (h : ∀ o a, δ.literal P o = some a → (A a.symbol ↔ A' a.symbol)) :
    δ.Accepted P A .closed ↔ δ.Accepted P A' .closed := by
  constructor
  · intro hδ
    refine ⟨⟨hδ.admissible.nonempty, fun l hl => ?_, hδ.admissible.disjoint,
      hδ.admissible.connected⟩, hδ.solvable, fun o a ha hA => hδ.complete o a ha ((h o a ha).2 hA)⟩
    obtain ⟨a, b, ha, hb, hA, hab⟩ := hδ.admissible.complementary l hl
    exact ⟨a, b, ha, hb, (h _ a ha).1 hA, hab⟩
  · intro hδ
    refine ⟨⟨hδ.admissible.nonempty, fun l hl => ?_, hδ.admissible.disjoint,
      hδ.admissible.connected⟩, hδ.solvable, fun o a ha hA => hδ.complete o a ha ((h o a ha).1 hA)⟩
    obtain ⟨a, b, ha, hb, hA, hab⟩ := hδ.admissible.complementary l hl
    exact ⟨a, b, ha, hb, (h _ a ha).2 hA, hab⟩

end Congr

namespace Programme

variable {Symbol : Type v} [DecidableEq Symbol] {I : Type u}

/-- Two sets of symbols that accept the same interactions give the same execution. -/
theorem execution_congr {P : Programme Symbol I} {R R' : Set Symbol}
    (h : ∀ δ : Interaction I,
      δ.Accepted P.clause (· ∈ R) .closed ↔ δ.Accepted P.clause (· ∈ R') .closed) :
    P.execution R = P.execution R' := by
  refine execution_eq_of_equiv (Quotient.congr (Equiv.subtypeEquivRight h) fun _ _ => Iff.rfl)
    (fun κ => ?_) (fun κ => ?_)
  · induction κ using Quotient.inductionOn with
    | h δ =>
      exact (residual_mk ((h δ.1).1 δ.2)).trans (residual_mk δ.2).symm
  · induction κ using Quotient.inductionOn with
    | h δ =>
      exact (classWeight_mk ((h δ.1).1 δ.2)).trans (classWeight_mk δ.2).symm

omit [DecidableEq Symbol] in
/-- When no list has a literal on `R`, the sets `R ∪ S` and `S` accept the same
interactions. -/
theorem accepted_union_iff {P : Programme Symbol I} {R S : Set Symbol}
    (hP : ∀ i, ListFree R (P.clause i)) (δ : Interaction I) :
    δ.Accepted P.clause (· ∈ R ∪ S) .closed ↔ δ.Accepted P.clause (· ∈ S) .closed :=
  accepted_congr_closed fun o a ha => by
    obtain ⟨i, -, hk⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ha)
    have hR : a.symbol ∉ R := fun hR => hP i _ (List.mem_of_getElem? hk) hR
    exact ⟨fun h => ((Set.mem_union _ _ _).1 h).resolve_left hR, fun h => Set.mem_union_right _ h⟩

/-- **Symbols without literals add nothing.** When no list has a literal on `R`, the
executions on `R ∪ S` and on `S` are equal. -/
theorem execution_union_of_listFree {P : Programme Symbol I} {R : Set Symbol}
    (hP : ∀ i, ListFree R (P.clause i)) (S : Set Symbol) :
    P.execution (R ∪ S) = P.execution S :=
  execution_congr (accepted_union_iff hP)

end Programme

namespace Series

variable {Symbol : Type u} [DecidableEq Symbol]

/-- **Symbols without literals add nothing**: `σ_{R ∪ S} = σ_S` when `σ` has no literal on
`R`. -/
theorem execution_union_of_noLiteralOn {σ : Series Symbol} {R : Set Symbol}
    (h : σ.NoLiteralOn R) (S : Set Symbol) : σ.execution (R ∪ S) = σ.execution S := by
  rw [← σ.execution_eq_clauseProgramme, ← σ.execution_eq_clauseProgramme]
  refine Programme.execution_union_of_listFree (fun E => ?_) S
  have := h E.1 E.2
  rw [← Configuration.mk_out E.1, Configuration.free_mk] at this
  exact this

end Series

/-! ## No symbol -/

section Empty

variable {Symbol : Type v} [DecidableEq Symbol] {I : Type u}

omit [DecidableEq Symbol] in
/-- On no symbol, an accepted interaction has no link. -/
theorem links_eq_nil_of_accepted_empty {P : I → Clause Symbol} {δ : Interaction I}
    (h : δ.Accepted P (· ∈ (∅ : Set Symbol)) .closed) : δ.links = [] := by
  cases hl : δ.links with
  | nil => rfl
  | cons l ls =>
    obtain ⟨a, b, -, -, ha, -⟩ :=
      h.admissible.complementary l (by rw [hl]; exact List.mem_cons_self ..)
    exact absurd ha (Set.notMem_empty _)

omit [DecidableEq Symbol] in
/-- On no symbol, the accepted interactions are the single instances. -/
theorem eq_single_of_accepted_empty {P : I → Clause Symbol} {δ : Interaction I}
    (h : δ.Accepted P (· ∈ (∅ : Set Symbol)) .closed) :
    ∃ i, δ = TranscendentalSyntax.Programme.single i := by
  have hl := links_eq_nil_of_accepted_empty h
  obtain ⟨insts, links⟩ := δ
  simp only at hl
  subst hl
  cases insts with
  | nil => exact absurd rfl h.admissible.nonempty
  | cons i rest =>
    cases rest with
    | nil => exact ⟨i, rfl⟩
    | cons j rest =>
      exfalso
      have h1 :=
        TranscendentalSyntax.Programme.eq_of_reaches rfl (h.admissible.connected 1 (by simp))
      exact absurd h1 Nat.one_ne_zero

omit [DecidableEq Symbol] in
/-- On no symbol, every single instance is accepted. -/
theorem accepted_single_empty (P : I → Clause Symbol) (i : I) :
    (TranscendentalSyntax.Programme.single i).Accepted P (· ∈ (∅ : Set Symbol)) .closed where
  admissible :=
    { nonempty := List.cons_ne_nil _ _
      complementary := fun _ hl => absurd hl List.not_mem_nil
      disjoint := List.nodup_nil
      connected := fun n hn => by
        have : n = 0 := by simpa [TranscendentalSyntax.Programme.single] using hn
        rw [this]
        exact Interaction.Reaches.refl 0 }
  solvable := ⟨Term.var, fun _ he => absurd he List.not_mem_nil⟩
  complete := fun _ _ _ hA => absurd hA (Set.notMem_empty _)

/-- The resolvent of a single instance is a variant of its list. -/
theorem resolvent_single_variant (P : I → Clause Symbol) (i : I) :
    Clause.Variant (P i) ((TranscendentalSyntax.Programme.single i).resolvent P) := by
  have h := (TranscendentalSyntax.Programme.residual_single_variant
    (TranscendentalSyntax.Programme.embed P) i).values
  have hv : ((TranscendentalSyntax.Programme.embed P).clauses i).values = P i :=
    congrFun (TranscendentalSyntax.Programme.embed_values P) i
  rw [hv, TranscendentalSyntax.Programme.residual_values,
    TranscendentalSyntax.Programme.embed_values] at h
  exact h

omit [DecidableEq Symbol] in
/-- A single instance has only the identity as automorphism. -/
theorem autCard_single (i : I) :
    InstanceIso.autCard (TranscendentalSyntax.Programme.single i : Interaction I) = 1 := by
  rw [InstanceIso.autCard, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun f g => InstanceIso.ext (Equiv.ext fun n => Fin.ext ?_)⟩, ⟨InstanceIso.refl _⟩⟩
  have h1 := (f.toEquiv n).2
  have h2 := (g.toEquiv n).2
  simp only [TranscendentalSyntax.Programme.single, List.length_cons, List.length_nil] at h1 h2
  omega

omit [DecidableEq Symbol] in
/-- The weight of a single instance is the weight of its index. -/
theorem groupoidWeight_single (w : I → ℝ≥0∞) (i : I) :
    groupoidWeight w (TranscendentalSyntax.Programme.single i) = w i := by
  rw [groupoidWeight, autCard_single, interactionWeight]
  simp [TranscendentalSyntax.Programme.single]

/-- On no symbol, the classes are the indices. -/
noncomputable def emptyClassEquiv (P : I → Clause Symbol) :
    I ≃ Execution P (· ∈ (∅ : Set Symbol)) .closed :=
  Equiv.ofBijective
    (fun i => Execution.mk P _ .closed (TranscendentalSyntax.Programme.single i)
      (accepted_single_empty P i))
    ⟨fun _ _ hij => TranscendentalSyntax.Programme.eq_of_isomorphic_single
        ((Execution.mk_eq_mk_iff _ _).1 hij),
      fun κ => by
        induction κ using Quotient.inductionOn with
        | h δ =>
          obtain ⟨i, hi⟩ := eq_single_of_accepted_empty δ.2
          exact ⟨i, Quotient.sound
            (show Interaction.Isomorphic (TranscendentalSyntax.Programme.single i) δ.1 by
              rw [hi]; exact Interaction.Isomorphic.refl _)⟩⟩

/-- **Execution on no symbol** gives back the series a programme presents. -/
theorem Programme.execution_empty (P : Programme Symbol I) : P.execution ∅ = P.series := by
  funext D
  have hres : ∀ i, P.residual ∅ (emptyClassEquiv P.clause i) = Configuration.mk (P.clause i) :=
    fun i => (Programme.residual_mk (accepted_single_empty P.clause i)).trans
      (mk_eq_mk_of_clauseVariant (resolvent_single_variant P.clause i).symm)
  have hwt : ∀ i, P.classWeight ∅ (emptyClassEquiv P.clause i) = P.weight i :=
    fun i => (Programme.classWeight_mk (accepted_single_empty P.clause i)).trans
      (groupoidWeight_single P.weight i)
  let e := (emptyClassEquiv P.clause).subtypeEquiv
    (p := fun i => Configuration.mk (P.clause i) = D) (q := fun κ => P.residual ∅ κ = D)
    fun i => by rw [hres]
  calc P.execution ∅ D
      = ∑' κ : {κ // P.residual ∅ κ = D}, P.classWeight ∅ κ := rfl
    _ = ∑' i : {i // Configuration.mk (P.clause i) = D}, P.classWeight ∅ (e i) :=
        (e.tsum_eq fun κ => P.classWeight ∅ κ.1).symm
    _ = ∑' i : {i // Configuration.mk (P.clause i) = D}, P.weight i :=
        tsum_congr fun i => hwt i.1
    _ = P.series D := rfl

end Empty

/-- **Staging on no symbol** (Paper III at 964c2c6a, Lemma 2.6 (LOG-006), rule (X2), first
part): `σ_∅ = σ`. -/
theorem Series.execution_empty {Symbol : Type u} [DecidableEq Symbol] (σ : Series Symbol) :
    σ.execution ∅ = σ :=
  (σ.programme.execution_empty).trans σ.programme_presents

/-! ## Sums of programmes -/

namespace Programme

variable {Symbol : Type v} {I : Type u} {J : Type u'}

/-- The series of a programme indexed by `I ⊕ J` is the sum of the series of its two parts. -/
theorem series_sumIndex (P : Programme Symbol (I ⊕ J)) :
    P.series = (⟨P.clause ∘ Sum.inl, P.weight ∘ Sum.inl⟩ : Programme Symbol I).series +
      (⟨P.clause ∘ Sum.inr, P.weight ∘ Sum.inr⟩ : Programme Symbol J).series := by
  funext E
  have h₁ : P.series E = ∑' i, {i | Configuration.mk (P.clause i) = E}.indicator P.weight i :=
    tsum_subtype {i | Configuration.mk (P.clause i) = E} P.weight
  have h₂ : (⟨P.clause ∘ Sum.inl, P.weight ∘ Sum.inl⟩ : Programme Symbol I).series E =
      ∑' i, {i | Configuration.mk (P.clause (Sum.inl i)) = E}.indicator
        (P.weight ∘ Sum.inl) i :=
    tsum_subtype {i | Configuration.mk (P.clause (Sum.inl i)) = E} (P.weight ∘ Sum.inl)
  have h₃ : (⟨P.clause ∘ Sum.inr, P.weight ∘ Sum.inr⟩ : Programme Symbol J).series E =
      ∑' j, {j | Configuration.mk (P.clause (Sum.inr j)) = E}.indicator
        (P.weight ∘ Sum.inr) j :=
    tsum_subtype {j | Configuration.mk (P.clause (Sum.inr j)) = E} (P.weight ∘ Sum.inr)
  rw [Pi.add_apply, h₁, h₂, h₃, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  rfl

end Programme

/-! ## Core programmes that require every literal -/

section Programmes

variable {Symbol : Type v} [DecidableEq Symbol] {ι : Type u}

/-- The programme at 1 of the values of a core programme, with weights. -/
abbrev valuesProgramme (Y : TranscendentalSyntax.Programme ι Symbol) (w : ι → ℝ≥0∞) :
    Programme Symbol ι :=
  ⟨Y.values, w⟩

/-- **The execution of a core programme that requires every literal** is the sum over its
classes: Paper III's execution of its values, read on the first paper's classes. -/
theorem execution_valuesProgramme {Y : TranscendentalSyntax.Programme ι Symbol} {A : Set Symbol}
    (h : RequiresAll Y (· ∈ A)) (w : ι → ℝ≥0∞) (D : Configuration Symbol) :
    (valuesProgramme Y w).execution A D =
      ∑' κ : {κ : ProgrammeExecution Y (· ∈ A) //
          Configuration.mk (ProgrammeExecution.resolvent Y (· ∈ A) κ) = D},
        groupoidWeight w (ProgrammeExecution.rep Y (· ∈ A) κ.1) := by
  have hres : ∀ κ, (valuesProgramme Y w).residual A (executionEquiv h κ) =
      Configuration.mk (ProgrammeExecution.resolvent Y (· ∈ A) κ) := by
    intro κ
    induction κ using Quotient.inductionOn with
    | h δ =>
      exact (Programme.residual_mk (P := valuesProgramme Y w) ((accepted_iff h).1 δ.2)).trans
        (mk_eq_mk_of_clauseVariant (ProgrammeExecution.resolvent_mk Y _ δ.1 δ.2))
  have hwt : ∀ κ, (valuesProgramme Y w).classWeight A (executionEquiv h κ) =
      groupoidWeight w (ProgrammeExecution.rep Y (· ∈ A) κ) := by
    intro κ
    induction κ using Quotient.inductionOn with
    | h δ =>
      exact (Programme.classWeight_mk (P := valuesProgramme Y w) ((accepted_iff h).1 δ.2)).trans
        (groupoidWeight_rep_mk Y w _ δ.2).symm
  let f := (executionEquiv h).subtypeEquiv
    (p := fun κ => Configuration.mk (ProgrammeExecution.resolvent Y (· ∈ A) κ) = D)
    (q := fun κ => (valuesProgramme Y w).residual A κ = D) fun κ => by rw [hres]
  calc (valuesProgramme Y w).execution A D
      = ∑' κ : {κ // (valuesProgramme Y w).residual A κ = D},
          (valuesProgramme Y w).classWeight A κ := rfl
    _ = ∑' κ : {κ : ProgrammeExecution Y (· ∈ A) //
          Configuration.mk (ProgrammeExecution.resolvent Y (· ∈ A) κ) = D},
          (valuesProgramme Y w).classWeight A (f κ) :=
        (f.tsum_eq fun κ => (valuesProgramme Y w).classWeight A κ.1).symm
    _ = _ := tsum_congr fun κ => hwt κ.1

end Programmes

/-! ## Hiding on configurations -/

section Hiding

variable {Symbol : Type v} [DecidableEq Symbol] {ι κ : Type u}
  {X : TranscendentalSyntax.Programme ι Symbol} {W : TranscendentalSyntax.Programme κ Symbol}
  {A B : Symbol → Prop}

/-- **Weighted hiding adequacy on configurations**: the package's
`weightedExecution_union_hide`, with the configurations of resolvents in place of labelled
residuals. When `W` avoids `A ⊆ B`, the classes of `W ⊎ Hide_A(X)` and of `W ⊎ X` on `B` with
resolvents of the configuration `D` weigh the same. -/
theorem tsum_resolvent_union_hide (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (wX : ι → ℝ≥0∞) (wW : κ → ℝ≥0∞) (D : Configuration Symbol) :
    ∑' c : {c : ProgrammeExecution (W.union (X.hide A)) B //
        Configuration.mk (ProgrammeExecution.resolvent _ B c) = D},
      groupoidWeight (Sum.elim wW (hiddenWeight X wX A)) (ProgrammeExecution.rep _ B c.1) =
    ∑' d : {d : ProgrammeExecution (W.union X) B //
        Configuration.mk (ProgrammeExecution.resolvent _ B d) = D},
      groupoidWeight (Sum.elim wW wX) (ProgrammeExecution.rep _ B d.1) := by
  have e₁ := tsum_subtype {c : ProgrammeExecution (W.union (X.hide A)) B |
      Configuration.mk (ProgrammeExecution.resolvent _ B c) = D}
    (fun c => groupoidWeight (Sum.elim wW (hiddenWeight X wX A)) (ProgrammeExecution.rep _ B c))
  have e₂ := tsum_subtype {d : ProgrammeExecution (W.union X) B |
      Configuration.mk (ProgrammeExecution.resolvent _ B d) = D}
    (fun d => groupoidWeight (Sum.elim wW wX) (ProgrammeExecution.rep _ B d))
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  rw [← (Equiv.sigmaFiberEquiv (TranscendentalSyntax.Programme.expansionClass X A W B hAB)).tsum_eq,
    tsum_sigma']
  refine tsum_congr fun d => ?_
  simp only [Equiv.sigmaFiberEquiv_apply]
  obtain ⟨c₀, hc₀⟩ := TranscendentalSyntax.Programme.expansionClass_surjective hAB hW d
  by_cases hd : Configuration.mk (ProgrammeExecution.resolvent (W.union X) B d) = D
  · rw [Set.indicator_of_mem (s := {d : ProgrammeExecution (W.union X) B |
      Configuration.mk (ProgrammeExecution.resolvent _ B d) = D}) hd,
      ← tsum_groupoidWeight_fibre hAB wX wW hc₀]
    refine tsum_congr fun c => Set.indicator_of_mem ?_ _
    have h1 :=
      mk_eq_mk_of_clauseVariant (TranscendentalSyntax.Programme.resolvent_expansionClass hAB c.1)
    rw [c.2] at h1
    exact h1.symm.trans hd
  · rw [Set.indicator_of_notMem (s := {d : ProgrammeExecution (W.union X) B |
      Configuration.mk (ProgrammeExecution.resolvent _ B d) = D}) hd]
    refine tsum_eq_zero_iff.2 fun c => Set.indicator_of_notMem (fun hc => hd ?_) _
    have h1 :=
      mk_eq_mk_of_clauseVariant (TranscendentalSyntax.Programme.resolvent_expansionClass hAB c.1)
    rw [c.2] at h1
    exact h1.trans hc

end Hiding

/-! ## Staging -/

namespace Series

variable {Symbol : Type u} [DecidableEq Symbol]

/-- The programme of a series as a core programme that requires every literal. -/
noncomputable def closedObject (σ : Series Symbol) :
    TranscendentalSyntax.Programme (Configuration Symbol) Symbol :=
  closedEmbed σ.programme.clause

/-- The clauses of a series as a core programme, with the requirement that its literals
present. -/
noncomputable def clauseObject (σ : Series Symbol) :
    TranscendentalSyntax.Programme {E : Configuration Symbol // σ E ≠ 0} Symbol :=
  TranscendentalSyntax.Programme.embed σ.clauseProgramme.clause

omit [DecidableEq Symbol] in
/-- The clauses of a series with no literal on `R` avoid `R`. -/
theorem clauseObject_avoids {σ : Series Symbol} {R : Set Symbol} (h : σ.NoLiteralOn R) :
    σ.clauseObject.Avoids (· ∈ R) := by
  intro a ha hR
  obtain ⟨b, ⟨E, hE⟩, hab⟩ := TranscendentalSyntax.Programme.requirement_embed.1 ha
  have hfree := h E.1 E.2
  rw [← Configuration.mk_out E.1, Configuration.free_mk] at hfree
  rw [hab.2.1] at hR
  exact hfree _ hE hR

omit [DecidableEq Symbol] in
theorem series_clauseObject (σ : Series Symbol) :
    (valuesProgramme σ.clauseObject σ.clauseProgramme.weight).series = σ := by
  have : valuesProgramme σ.clauseObject σ.clauseProgramme.weight = σ.clauseProgramme := by
    simp only [valuesProgramme, clauseObject, TranscendentalSyntax.Programme.embed_values]
  rw [this]
  exact σ.clauseProgramme_presents

omit [DecidableEq Symbol] in
theorem series_closedObject (σ : Series Symbol) :
    (valuesProgramme σ.closedObject σ).series = σ := by
  have : valuesProgramme σ.closedObject σ = σ.programme := by
    simp only [valuesProgramme, closedObject, closedEmbed_values]
    rfl
  rw [this]
  exact σ.programme_presents

/-- **The hidden core programme presents the execution.** The values of `Hide_R(X)`, with the
weights `w(Γ)/|Aut Γ|` of the classes, present `σ_R`. -/
theorem series_hidden (σ : Series Symbol) (R : Set Symbol) :
    (valuesProgramme (σ.closedObject.hide (· ∈ R))
      (hiddenWeight σ.closedObject σ (· ∈ R))).series = σ.execution R := by
  funext E
  have hX : RequiresAll σ.closedObject (· ∈ R) := requiresAll_closedEmbed _ _
  have hprog : valuesProgramme σ.closedObject σ = σ.programme := by
    simp only [valuesProgramme, closedObject, closedEmbed_values]
    rfl
  rw [execution, ← hprog, execution_valuesProgramme hX]
  exact (Equiv.subtypeEquivRight
    (p := fun κ => Configuration.mk ((σ.closedObject.hide (· ∈ R)).values κ) = E)
    (q := fun κ => Configuration.mk (ProgrammeExecution.resolvent σ.closedObject (· ∈ R) κ) = E)
    fun κ => by
      rw [show (σ.closedObject.hide (· ∈ R)).values κ =
          ProgrammeExecution.resolvent σ.closedObject (· ∈ R) κ from
        ProgrammeExecution.residual_values _ _ κ]).tsum_eq
    (fun κ => hiddenWeight σ.closedObject σ (· ∈ R) κ.1)

/-- **Staging** (Paper III at 964c2c6a, Lemma 2.6 (LOG-006), rule (X2) at 1):
`(σ_R + τ)_S = (σ + τ)_{R ∪ S}` when `τ` has no literal on `R`. -/
theorem execution_staging (σ τ : Series Symbol) {R S : Set Symbol} (hτ : τ.NoLiteralOn R) :
    (σ.execution R + τ).execution S = (σ + τ).execution (R ∪ S) := by
  have hAB : ∀ s, s ∈ R → s ∈ R ∪ S := fun _ hs => Or.inl hs
  have hU : RequiresAll (τ.clauseObject.union σ.closedObject) (· ∈ R ∪ S) :=
    requiresAll_union_right (requiresAll_closedEmbed _ _)
  have hH : RequiresAll (τ.clauseObject.union (σ.closedObject.hide (· ∈ R))) (· ∈ R ∪ S) :=
    requiresAll_union_right (requiresAll_hide (requiresAll_closedEmbed _ _))
  have hsU : (valuesProgramme (τ.clauseObject.union σ.closedObject)
      (Sum.elim τ.clauseProgramme.weight σ)).series = σ + τ := by
    rw [Programme.series_sumIndex, add_comm]
    exact congrArg₂ (· + ·) σ.series_closedObject τ.series_clauseObject
  have hsH : (valuesProgramme (τ.clauseObject.union (σ.closedObject.hide (· ∈ R)))
      (Sum.elim τ.clauseProgramme.weight (hiddenWeight σ.closedObject σ (· ∈ R)))).series =
        σ.execution R + τ := by
    rw [Programme.series_sumIndex, add_comm]
    exact congrArg₂ (· + ·) (σ.series_hidden R) τ.series_clauseObject
  rw [← execution_union_of_noLiteralOn ((σ.execution_noLiteralOn R).add hτ) S,
    ← Programme.Presents.execution_eq hsH, ← Programme.Presents.execution_eq hsU]
  funext D
  rw [execution_valuesProgramme hH, execution_valuesProgramme hU]
  exact tsum_resolvent_union_hide hAB (clauseObject_avoids hτ) σ τ.clauseProgramme.weight D

/-- **Staging needs its condition** (Paper III at 964c2c6a, Lemma 2.6 (LOG-006), rule (X2)):
`(σ_R + τ)_S = (σ + τ)_{R ∪ S}` holds for every `σ` and `S` exactly when `τ` has no literal
on `R`. Already `σ = 0` and `S = ∅` force the condition, since `σ_R` has no literal on `R`. -/
theorem staging_iff (τ : Series Symbol) (R : Set Symbol) :
    (∀ (σ : Series Symbol) (S : Set Symbol),
      (σ.execution R + τ).execution S = (σ + τ).execution (R ∪ S)) ↔ τ.NoLiteralOn R := by
  refine ⟨fun h E hE => ?_, fun hτ σ S => execution_staging σ τ hτ⟩
  have h0 := h 0 ∅
  rw [execution_empty, zero_add, Set.union_empty] at h0
  refine τ.execution_noLiteralOn R E ?_
  rw [← h0]
  exact fun h' => hE (add_eq_zero.1 h').2

end Series

end Contraction.AtOne
