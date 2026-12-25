import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.NegativeLeaves

/-!
# The spare clause

Step (g) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed in Paper III
(Logic) Section 5.6 (label `proofs:thm:rec-tight`), compares two sums of recorded block tests at
a half wire `E = [a_j^-(y)] P`: "let `θ` and `θ'` be the sums of the recorded block tests with
`aux^j = 0` and with the spare clause `[a_j^+(b)]` as `aux^j`, the other leaf parts being the
same; so `θ' = θ + [a_j^+(b)]`. The accepted interactions of `u + θ'` are those of `u + θ` and
those with an instance of the spare clause, among them `E` and the spare clause linked at `j`,
whose residual is `P[y := b]`. So the outcome of `u + θ'` is that of `u + θ` plus a series
`c ≠ 0`, as the weights are positive; `F_rec` accepts both (Lemma rec-blocks (1)), which
exactness forbids." This module proves the facts that this uses; the module `HalfWires` draws
the conclusion.

* **`F_rec` is exact** (`accepted_apply_ne_top`, `RecAccepts.eq_zero_of_add`,
  `recFocusAtOne_eq_zero_of_add`): if `F_rec` accepts `x` and `x + c`, then `c = 0`, as stated
  in the appendix with the proofs of Section 5.6 (label `proofs:app-rec`): the weight `1` of
  `x = δ_K + rec(K)` at the record-free `K` makes `x + c = δ_K + rec(K)`, and the weights of `x`
  are finite; on the scalars of Prog at 1 through `recFocusAtOne_iff`.
* **The classes with and without an instance of the right part** (`execution_sum_apply`,
  `Programme.sum_presents`): the execution of `P.sum Q` is that of `P`, from the classes without
  an instance of `Q` (`tsum_left_eq_execution`, through `leftClassEquiv`), plus the classes with
  one.
* **A clause linked to nothing** (`ArgsAt`, `ArgsAt.map_rename`, `ArgsAt.of_variant`,
  `argsAt_out_mk`, `argsAt_out_mul`, `argsAt_out_of_free`, `argsAt_add`, `argsAt_single`,
  `argsAt_recordSeries`, `execution_add_single_of_argsAt`): a clause `[g]` with a ground argument
  takes part in no accepted interaction when the literals at its symbol with the other sign have
  other ground arguments: its literal is linked to one of them
  (`Interaction.exists_linked_literal`), and a solution would make the two arguments equal
  (`Interaction.subst_rename_eq_of_linked`).
* **`A_#^d` with the spare clause** (`spareClause`, `spareGenerators`, `liesOn_spareClause`,
  `liesOn_spareGenerators`, `relabel_spareClause`, `relabel_spareGenerators`,
  `spareInterpretation`, `spareInterpretation_mem`, `spareLeafGenerators`,
  `leafGenerators_spare`, `points_spareInterpretation`): the paper's marked counting atom, the
  tight type whose points are the closure of `q_n^d M + rec(M)` and `q_n^d M + [a^+(b)] + rec(M)`.
  The interpretation `shapeInterpretation` (module `UniformRecords`), used for steps (b) to (f),
  has the first generators only; the spare clause as an auxiliary clause needs the second, as by
  hand `[a^-(y)]` passes every `q_n^d M + rec(M)` but meets `q_1^d + [a^+(b)]` in `2 δ_∅`.
* **The leaf facts with the spare clause** (`argsAt_signedShape`, `argsAt_singleton`,
  `leaf_spareGenerator_mark`, `leafPart_spare_generated`, `leafPart_spare_polar`), facts (L1)
  and (L2) of the proof of the lemma "Recorded block tests" (LOG-153): at a generated leaf, the
  spare clause of a generator takes part in no accepted interaction, as `b` is neither the mark
  nor `c_0` (`execution_add_single_of_argsAt`); at a polar leaf with the spare clause as `aux`,
  (L1) holds as the series is a generator of the tests, and (L2) is part (3) of the lemma
  "Records count instances" (LOG-152), being placed in Paper III (Logic) Section 5.6, for
  `v + [a^+(b)]` (`recordsCount_single`), whose hypothesis holds as `v` passes the generators
  with the spare clause. The paper's argument for this (L2), by exactness after putting `∅` for
  `E`, is not needed.
* **Recorded block tests with the spare clause** (`spareAux`, `spareAux_empty`, `leafPart_spare`,
  `spareBlockTests_mem_tests`, `sum_spareAux`, `blockTests_spareAux_singleton`): part (1) of the
  lemma "Recorded block tests" (LOG-153), being placed in Paper III (Logic) Section 5.6 (label
  `proofs:lem:rec-blocks`), for `A_#^d` with the spare clause, with the spare clause as `aux^j`
  at leaves `j` with the sign `-`; with the spare clause at one leaf `j`, `θ' = θ + [a_j^+(b)]`,
  as `j` lies in one block.
* **Count points** (`countPoint_spare`): with the spare clause at no leaf (`spareAux_empty`),
  these are the recorded block tests of `A_#^d`, so a point of `A_#^d` with the spare clause is a
  count point (`CountPoint`, module `NegativeLeaves`), as steps (e) and (f) need, although it need
  not be a point of `A_#^d`.
* **The class of a clause with one literal and the spare clause** (`exists_execution_add_spare`):
  if `σ` has a clause `E` whose only literal is `j^τ(y)`, once, then
  `(σ + [j^{τ.flip}(t)])_R = σ_R + c` with `c ≠ 0`, as the clause `E` capped by the new clause
  is accepted (`Interaction.capped_accepted`), has an instance of it (`countP_rep`) and a
  positive weight: every weight is positive and the automorphisms are finitely many. Its
  residual `P[y := t]` is not needed.

Core declarations used: `Interaction.capped_accepted`, `Interaction.exists_linked_literal`,
`Interaction.literalPositions`, `Interaction.mem_literalPositions` (from `Execution.Caps`);
`Interaction.subst_rename_eq_of_linked`, `Term.subst_of_vars_eq_nil` (from `Interactions.LinkEnds`);
`Interaction.item_eq_some`, `Interaction.literal_eq_some` (from `Interactions.Occurrences`);
`Interaction`, `Interaction.literal` (from `Interactions.Interaction`); `Interaction.Accepted` (from
`Execution.Completion`); `Execution`, `Execution.mk`, `Execution.rep`, `Execution.rep_accepted`
(from `Execution.Execution`); `Term.Absent` (from `Terms.Unification.PrincipalUnifier`); `Term`,
`Term.subst` (from `Terms.Term`); `Literal`, `Item`, `Clause`, `Term.rename`, `Item.rename` (from
`Interactions.Literals`); `Term.vars` (from `Interactions.Renaming`); `Sign`, `Sign.flip`,
`Sign.flip_flip`, `Sign.flip_ne` (from `Interactions.Sign`). Package declarations used:
`recFocusAtOne`, `recFocusAtOne_iff`, `scalarSeries`, `scalarSeries_add`, `scalarSeries_zero`,
`scalarSeries_injective`, `recordSeries`, `recordSeries_apply`, `Configuration.RecordFree`,
`Configuration.recordFree_one` (from `Records`); `RecAccepts`, `noLiteralOn_recordSeries`,
`shift_free`, `shift_recordFree`, `Configuration.free_of_free_univ` (from `AtomTests`);
`accepted_apply_of_recordFree`, `Series.single_apply_self`, `Series.single_apply_of_ne` (from
`LabelledClasses`); `recordsCount_single` (from `RecordsCount`); `tsum_left_eq_execution`,
`countP_rep` (from `AtOne.ProgrammeSums`); `Programme`, `Programme.sum`, `Programme.Presents`,
`Programme.execution`, `Programme.execution_apply`, `Programme.residual`, `Programme.classWeight`,
`Programme.classWeight_mk`, `Series`, `Series.single`, `Series.execution`, `Series.clauseProgramme`,
`Series.clauseProgramme_presents`, `Series.LiesOn`, `Configuration.out`, `Configuration.mk_out`,
`Configuration.heads` (from `AtOne.Series`); `Programme.series_sumIndex` (from `AtOne.Staging`);
`Programme.Presents.execution_eq` (from `AtOne.Presentation`); `Programme.series_of_unique` (from
`AtOne.Cappings`); `groupoidWeight`, `interactionWeight` (from `Execution.Weighted.Weights`);
`Series.relabel`, `Configuration.relabel_mk` (from `AtOne.Relabelling`); `Configuration`,
`Configuration.mk`, `Configuration.mk_eq_mk`, `Configuration.mk_mul_mk`, `Variant` (from
`ConfigurationAlgebra.Configuration`); `Configuration.Free`, `Configuration.free_mk`,
`Configuration.free_one` (from `ConfigurationAlgebra.Algebra`); `Configuration.components` (from
`ConfigurationAlgebra.Components`); `CalculusProg` (from `Prog/Calculus`); `SortedSeries` (from
`Prog/Rules`); `Formula`, `Formula.leaves`, `Formula.DistinctLeaves`, `Switching`,
`Switching.blocks`, `Switching.wellFormed`, `Switching.WellFormed` (from `Switchings`); `LeafPart`,
`LeafPart.of_execute`, `Shifts`, `blockTest`, `blockTests`, `blockTests_mem_tests`,
`Formula.points`, `Formula.tests` (from `BlockTests`); `polarOn`, `closureOn`, `subset_closureOn`,
`signedOn`, `flipSigns`, `flipSigns_flipSigns`, `Series.LiesOn.add`, `Series.liesOn_single`
(from `InterfacePolars`); `Series.liesOn_zero` (from `AtOne.Series`); `Interpretation`,
`tightInterpretations`,
`leafGenerators`, `sideGenerators`, `posSigns`, `negSigns`, `polarOn_relabel`, `polarOn_congr`,
`swap_image_singleton`, `Series.relabel_add`, `Series.relabel_single` (from `Interpretations`);
`relabel_shapeGenerators`, `passesBlockTests_of_tests` (from `UniformRecords`); `recordShifts`,
`recordShifts_isShift`,
`recordShifts_record`, `shapeGenerators`, `heads_signedShape_subset`, `singleton_subset_signedOn`,
`heads_literal_subset`, `liesOn_shapeGenerators`, `LeafKind`, `kindMain`, `kindAux` (from
`RecordedBlockTests`); `markShape`, `leaf_generator_mark`, `leaf_polar_shape` (from `LeafFacts`);
`signedShape` (from `ShapeTests`); `countAt`, `eq_of_countAt_le_one`, `Configuration.literalCount`,
`Configuration.literalCount_eq_countAt_out`, `Switching.exists_mem_blocks` (from `LeafLinks`);
`eq_literal_of_rename` (from `LeafPartition`); `countKind`, `countKind_of_pos`, `countKind_of_neg`,
`kindAux_countKind_of_pos`, `CountPoint` (from `NegativeLeaves`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets CategoryTheory MonoidalCategory
open scoped ENNReal

universe u v

variable {Sym : Type u} [DecidableEq Sym]

/-! ## `F_rec` is exact -/

section Exactness

omit [DecidableEq Sym] in
/-- The weights of an accepted scalar `δ_K + rec(K)` are finite. -/
theorem accepted_apply_ne_top (m : Sym) (K D : Configuration Sym) :
    (Series.single K 1 + recordSeries m K) D ≠ ⊤ := by
  classical
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · by_cases h : D = K
    · rw [h, Series.single_apply_self]
      exact ENNReal.one_ne_top
    · rw [Series.single_apply_of_ne 1 h]
      exact ENNReal.zero_ne_top
  · rw [recordSeries_apply]
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top
      (Multiset.card (Configuration.components K))) ?_
    refine (Multiset.sum_le_card_nsmul _ 1 fun x hx => ?_).trans (by simp)
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx
    unfold Series.single
    split_ifs <;> simp

omit [DecidableEq Sym] in
/-- **`F_rec` is exact**: if it accepts the series `x` and `x + c`, then `c = 0`, as the weight
`1` of `x = δ_K + rec(K)` at the configuration `K`, free of records, makes
`x + c = δ_K + rec(K)`. -/
theorem RecAccepts.eq_zero_of_add {m : Sym} {x c : Series Sym} (hx : RecAccepts m x)
    (hc : RecAccepts m (x + c)) : c = 0 := by
  obtain ⟨K, hK, hKr, rfl⟩ := hx
  obtain ⟨K', hK', -, h⟩ := hc
  have hKK : K' = K := by
    have h1 := congrFun h K
    rw [Pi.add_apply, accepted_apply_of_recordFree m hK hKr, Series.single_apply_self,
      accepted_apply_of_recordFree m hK' hKr] at h1
    by_contra hne
    rw [Series.single_apply_of_ne 1 (Ne.symm hne)] at h1
    simp at h1
  subst hKK
  funext D
  have h2 := congrFun h D
  rw [Pi.add_apply] at h2
  exact (ENNReal.add_right_inj (accepted_apply_ne_top m K' D)).1 (h2.trans (add_zero _).symm)

omit [DecidableEq Sym] in
/-- **`F_rec` on the scalars of Prog at 1 is exact** (`recFocusAtOne_iff`): if it accepts the
scalars with the series `σ` and `σ + c`, then `c = 0`. -/
theorem recFocusAtOne_eq_zero_of_add {m : Sym}
    {s s' : 𝟙_ (CalculusProg Sym) ⟶ 𝟙_ (CalculusProg Sym)}
    {c : SortedSeries Sym (PEmpty.{u + 1} ⊕ PEmpty.{u + 1})} (hs : recFocusAtOne m s)
    (hs' : recFocusAtOne m s') (h : s'.series = s.series + c) : c = 0 := by
  obtain ⟨K, hK, hKr, hsK⟩ := (recFocusAtOne_iff m s).1 hs
  obtain ⟨K', hK', hK'r, hs'K⟩ := (recFocusAtOne_iff m s').1 hs'
  have hc : scalarSeries c = 0 := RecAccepts.eq_zero_of_add ⟨K, hK, hKr, hsK⟩
    (by rw [← scalarSeries_add, ← h]; exact ⟨K', hK', hK'r, hs'K⟩)
  exact scalarSeries_injective (hc.trans scalarSeries_zero.symm)

end Exactness

/-! ## The classes with and without an instance of the right part -/

section Classes

variable {I K : Type v} (P : Programme Sym I) (Q : Programme Sym K) (R : Set Sym)

/-- **The classes with and without an instance of the right part**: the execution of `P.sum Q`
is that of `P`, from the classes without an instance of `Q` (`tsum_left_eq_execution`), plus the
classes with one. -/
theorem execution_sum_apply (D : Configuration Sym) :
    (P.sum Q).execution R D = P.execution R D +
      ∑' κ : {κ : Execution (P.sum Q).clause (· ∈ R) .closed //
        (Execution.rep (P.sum Q).clause (· ∈ R) .closed κ).instances.countP Sum.isRight ≠ 0 ∧
          (P.sum Q).residual R κ = D}, (P.sum Q).classWeight R κ := by
  rw [← tsum_left_eq_execution P Q R D, Programme.execution_apply]
  have e : ∀ p : Execution (P.sum Q).clause (· ∈ R) .closed → Prop,
      ∑' κ : {κ // p κ}, (P.sum Q).classWeight R κ =
        ∑' κ, {κ | p κ}.indicator ((P.sum Q).classWeight R) κ :=
    fun p => tsum_subtype {κ | p κ} _
  rw [e, e, e, ← tsum_add]
  refine tsum_congr fun κ => ?_
  by_cases h0 : (Execution.rep (P.sum Q).clause (· ∈ R) .closed κ).instances.countP
      Sum.isRight = 0 <;> by_cases hD : (P.sum Q).residual R κ = D <;>
    simp [Set.indicator, h0, hD]

end Classes

omit [DecidableEq Sym] in
/-- The sum of two programmes presents the sum of their series. -/
theorem Programme.sum_presents {I K : Type u} {P : Programme Sym I} {Q : Programme Sym K}
    {σ τ : Series Sym} (hP : P.Presents σ) (hQ : Q.Presents τ) : (P.sum Q).Presents (σ + τ) := by
  rw [Programme.Presents, Programme.series_sumIndex]
  exact congrArg₂ (· + ·) hP hQ

/-! ## A clause linked to nothing -/

section Unlinked

/-- **The arguments at `a` with the sign `τ`**: those of the literals of the list at `a` with the
sign `τ` lie in `T`. -/
def ArgsAt (a : Sym) (τ : Sign) (T : Set (Term Sym)) (L : Clause Sym) : Prop :=
  ∀ x : Literal Sym, Item.literal x ∈ L → x.symbol = a → x.sign = τ → x.arg ∈ T

variable {a : Sym} {τ : Sign} {T : Set (Term Sym)}

omit [DecidableEq Sym] in
/-- `ArgsAt` survives renaming, for ground arguments. -/
theorem ArgsAt.map_rename (hT : ∀ t ∈ T, ∀ θ : ℕ → Term Sym, t.subst θ = t) {L : Clause Sym}
    (h : ArgsAt a τ T L) (f : ℕ → ℕ) : ArgsAt a τ T (L.map (Item.rename f)) := by
  intro y hy hya hyτ
  obtain ⟨x, hx, hxy⟩ := List.mem_map.1 hy
  obtain ⟨z, rfl, rfl⟩ := eq_literal_of_rename hxy
  have hz := h z hx hya hyτ
  show z.arg.rename f ∈ T
  rw [Term.rename, hT _ hz]
  exact hz

omit [DecidableEq Sym] in
/-- `ArgsAt` passes to variants, for ground arguments. -/
theorem ArgsAt.of_variant (hT : ∀ t ∈ T, ∀ θ : ℕ → Term Sym, t.subst θ = t) {L L' : Clause Sym}
    (h : ArgsAt a τ T L) (hv : Variant L L') : ArgsAt a τ T L' := by
  obtain ⟨σ, hσ⟩ := hv
  exact fun y hy => h.map_rename hT σ y (hσ.symm.subset hy)

omit [DecidableEq Sym] in
theorem argsAt_out_mk (hT : ∀ t ∈ T, ∀ θ : ℕ → Term Sym, t.subst θ = t) {L : Clause Sym}
    (h : ArgsAt a τ T L) : ArgsAt a τ T (Configuration.out (Configuration.mk L)) :=
  h.of_variant hT (Configuration.mk_eq_mk.1 (Configuration.mk_out (Configuration.mk L))).symm

omit [DecidableEq Sym] in
/-- `ArgsAt` holds in a product when it holds in both factors. -/
theorem argsAt_out_mul (hT : ∀ t ∈ T, ∀ θ : ℕ → Term Sym, t.subst θ = t)
    {C D : Configuration Sym} (hC : ArgsAt a τ T (Configuration.out C))
    (hD : ArgsAt a τ T (Configuration.out D)) : ArgsAt a τ T (Configuration.out (C * D)) := by
  rw [← Configuration.mk_out C, ← Configuration.mk_out D, Configuration.mk_mul_mk]
  refine argsAt_out_mk hT fun y hy => ?_
  rcases List.mem_append.1 hy with hy | hy
  · exact hC y hy
  · exact hD.map_rename hT _ y hy

omit [DecidableEq Sym] in
/-- A configuration without literals at `a` satisfies `ArgsAt` at `a` trivially. -/
theorem argsAt_out_of_free {E : Configuration Sym} (h : E.Free {a}) :
    ArgsAt a τ T (Configuration.out E) := by
  intro x hx hxa _
  rw [← Configuration.mk_out E, Configuration.free_mk] at h
  exact absurd (Set.mem_singleton_iff.2 hxa) (h _ hx)

omit [DecidableEq Sym] in
theorem argsAt_add {σ σ' : Series Sym}
    (hσ : ∀ E, σ E ≠ 0 → ArgsAt a τ T (Configuration.out E))
    (hσ' : ∀ E, σ' E ≠ 0 → ArgsAt a τ T (Configuration.out E)) :
    ∀ E, (σ + σ') E ≠ 0 → ArgsAt a τ T (Configuration.out E) := fun E hE => by
  by_cases h : σ E = 0
  · exact hσ' E (by rwa [Pi.add_apply, h, zero_add] at hE)
  · exact hσ E h

omit [DecidableEq Sym] in
theorem argsAt_single {C : Configuration Sym} (w : ℝ≥0∞)
    (h : ArgsAt a τ T (Configuration.out C)) :
    ∀ E, Series.single C w E ≠ 0 → ArgsAt a τ T (Configuration.out E) := fun E hE => by
  by_cases hEC : E = C
  · rw [hEC]
    exact h
  · exact absurd (Series.single_apply_of_ne w hEC) hE

omit [DecidableEq Sym] in
theorem argsAt_recordSeries (m : Sym) {M : Configuration Sym} (hM : M.Free Set.univ) :
    ∀ E, recordSeries m M E ≠ 0 → ArgsAt a τ T (Configuration.out E) := fun E hE =>
  argsAt_out_of_free (noLiteralOn_recordSeries m hM {a} E hE)

/-- **A clause linked to nothing adds no class.** Let `g` be a literal at a symbol of `R`, with a
ground argument, and let the literals of the clauses of `σ` at its symbol with the other sign
have ground arguments other than that of `g` (`ArgsAt`). Then the clause `[g]` takes part in no
accepted interaction of `σ + [g]` on `R`: its literal must be linked, to a literal with the other
sign, which is not in `[g]` and whose argument does not unify with that of `g`. So
`(σ + [g])_R = σ_R`. -/
theorem execution_add_single_of_argsAt {σ : Series Sym} {R : Set Sym} {g : Literal Sym}
    (hgR : g.symbol ∈ R) (hg : ∀ θ : ℕ → Term Sym, g.arg.subst θ = g.arg)
    (hT : ∀ t ∈ T, (∀ θ : ℕ → Term Sym, t.subst θ = t) ∧ t ≠ g.arg)
    (hσ : ∀ E, σ E ≠ 0 → ArgsAt g.symbol g.sign.flip T (Configuration.out E)) :
    (σ + Series.single (Configuration.mk [.literal g]) 1).execution R = σ.execution R := by
  classical
  let Q : Programme Sym PUnit.{u + 1} := ⟨fun _ => [.literal g], fun _ => 1⟩
  have hPQ := Programme.sum_presents (Series.clauseProgramme_presents σ)
    (Programme.series_of_unique Q)
  funext D
  rw [← hPQ.execution_eq R, execution_sum_apply,
    (Series.clauseProgramme_presents σ).execution_eq R]
  conv_rhs => rw [← add_zero (σ.execution R D)]
  congr 1
  refine tsum_eq_zero_iff.2 fun κ => ?_
  exfalso
  obtain ⟨κ, hκ, -⟩ := κ
  have hδ := Execution.rep_accepted (σ.clauseProgramme.sum Q).clause (· ∈ R) .closed κ
  obtain ⟨i, hi, hir⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero hκ)
  obtain ⟨k, rfl⟩ : ∃ k, i = Sum.inr k := by
    cases i with
    | inl _ => simp at hir
    | inr k => exact ⟨k, rfl⟩
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hi
  have hlit : (Execution.rep (σ.clauseProgramme.sum Q).clause (· ∈ R) .closed κ).literal
      (σ.clauseProgramme.sum Q).clause ⟨n, 0⟩ = some g :=
    Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨Sum.inr k, hn, rfl⟩)
  have hend := hδ.complete ⟨n, 0⟩ g hlit hgR
  obtain ⟨o', y, hlk, hy, hys, hyt⟩ := Interaction.exists_linked_literal hδ.admissible hend hlit
  obtain ⟨i', -, hq'⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hy)
  cases i' with
  | inr k' =>
    have hyg : Item.literal y ∈ ([.literal g] : Clause Sym) := List.mem_of_getElem? hq'
    rw [List.mem_singleton, Item.literal.injEq] at hyg
    rw [hyg] at hyt
    exact Sign.flip_ne g.sign hyt.symm
  | inl E =>
    have hyE : Item.literal y ∈ Configuration.out E.1 := List.mem_of_getElem? hq'
    obtain ⟨hground, hne⟩ := hT _ (hσ E.1 E.2 y hyE hys hyt)
    obtain ⟨θ, hθ⟩ := hδ.solvable
    have heq := Interaction.subst_rename_eq_of_linked hθ hlk hlit hy hground
    rw [Term.rename, hg, hg] at heq
    exact hne heq.symm

end Unlinked

/-! ## The marked counting atoms with the spare clause -/

section Spare

/-- **The spare clause** `[a^τ(b)]` at `a`, with the weight `1`. -/
noncomputable def spareClause (a : Sym) (τ : Sign) (b : Term Sym) : Series Sym :=
  Series.single (Configuration.mk [.literal ⟨τ, a, b⟩]) 1

/-- **The generators of `A_#^d` with the spare clause**, at `a` with the sign `τ`: those of the
shapes `𝒬`, `Q M + rec(M)`, and the same with the spare clause, `Q M + rec(M) + [a^τ(b)]`. -/
noncomputable def spareGenerators (m a : Sym) (τ : Sign) (𝒬 : Set (List (Term Sym)))
    (b : Term Sym) : Set (Series Sym) :=
  shapeGenerators m a τ 𝒬 ∪ (· + spareClause a τ b) '' shapeGenerators m a τ 𝒬

omit [DecidableEq Sym] in
theorem liesOn_spareClause {t : Sym → Sign} (a : Sym) (b : Term Sym) :
    (spareClause a (t a) b).LiesOn (signedOn t {a}) :=
  Series.liesOn_single 1 (heads_literal_subset (t := t) b)

omit [DecidableEq Sym] in
theorem liesOn_spareGenerators {m a : Sym} {t : Sym → Sign} (𝒬 : Set (List (Term Sym)))
    (b : Term Sym) : ∀ v ∈ spareGenerators m a (t a) 𝒬 b, v.LiesOn (signedOn t {a}) := by
  rintro v (hv | ⟨v, hv, rfl⟩)
  · exact liesOn_shapeGenerators 𝒬 v hv
  · exact (liesOn_shapeGenerators 𝒬 v hv).add (liesOn_spareClause a b)

omit [DecidableEq Sym] in
theorem relabel_spareClause (e : Sym ≃ Sym) (a : Sym) (τ : Sign) (b : Term Sym) :
    (spareClause a τ b).relabel e = spareClause (e a) τ b := by
  rw [spareClause, spareClause, Series.relabel_single, Configuration.relabel_mk]
  rfl

omit [DecidableEq Sym] in
/-- **Relabelling the generators with the spare clause**: those at `o`, relabelled along `e`, are
those at `e o`. -/
theorem relabel_spareGenerators (e : Sym ≃ Sym) (m o : Sym) (τ : Sign)
    (𝒬 : Set (List (Term Sym))) (b : Term Sym) :
    Series.relabel e '' spareGenerators m o τ 𝒬 b = spareGenerators m (e o) τ 𝒬 b := by
  rw [spareGenerators, spareGenerators, Set.image_union, ← relabel_shapeGenerators e m o τ 𝒬,
    Set.image_image, Set.image_image]
  congr 1
  exact Set.image_congr fun v _ => by rw [Series.relabel_add, relabel_spareClause]

variable {Atom : Type v}

omit [DecidableEq Sym] in
/-- **The interpretation by `A_#^d` with the spare clause**: each atom `α` stands for the tight
type on `{o}` whose points are generated by `Q M + rec(M)` and `Q M + rec(M) + [o^+(b)]`, for
the shapes `Q` of `𝒬 α`. With `𝒬 α` the shapes `q_k^{d α}`, this is the marked counting atom
`A_#^{d α}` of the paper, with its spare clause. -/
noncomputable def spareInterpretation (m o : Sym) (𝒬 : Atom → Set (List (Term Sym)))
    (b : Term Sym) : Interpretation Atom Sym :=
  fun α => spareGenerators m o .pos (𝒬 α) b

omit [DecidableEq Sym] in
theorem spareInterpretation_mem (m o : Sym) (𝒬 : Atom → Set (List (Term Sym))) (b : Term Sym) :
    spareInterpretation m o 𝒬 b ∈ tightInterpretations o :=
  fun α => liesOn_spareGenerators (t := posSigns) (a := o) (𝒬 α) b

/-- **The generators of the leaves of `A_#^d` with the spare clause**, read at the leaves: at a
leaf with the sign `+`, the generators with the sign `+`; at a leaf with the sign `-`, all its
points, the polar of the generators. -/
noncomputable def spareLeafGenerators (m : Sym) (s : Sym → Sign)
    (𝒬 : Sym → Set (List (Term Sym))) (b : Term Sym) (a : Sym) : Set (Series Sym) :=
  if s a = .pos then spareGenerators m a .pos (𝒬 a) b
  else polarOn (RecAccepts m) s {a} (spareGenerators m a .pos (𝒬 a) b)

/-- The leaves of the interpretation with the spare clause have the generators
`spareLeafGenerators`. -/
theorem leafGenerators_spare {m o : Sym} {atom : Sym → Atom} {s : Sym → Sign}
    {𝒬 : Atom → Set (List (Term Sym))} {b : Term Sym} (a : Sym) :
    leafGenerators (RecAccepts m) o atom s (spareInterpretation m o 𝒬 b) a =
      spareLeafGenerators m s (fun a => 𝒬 (atom a)) b a := by
  cases hs : s a with
  | pos =>
    simp only [leafGenerators, spareInterpretation, hs, sideGenerators, spareLeafGenerators,
      ↓reduceIte]
    rw [relabel_spareGenerators, Equiv.swap_apply_left]
  | neg =>
    have hU : ∀ x ∈ spareGenerators m o .pos (𝒬 (atom a)) b,
        x.LiesOn (signedOn (flipSigns negSigns) {o}) :=
      liesOn_spareGenerators (t := posSigns) (a := o) _ b
    simp only [leafGenerators, spareInterpretation, hs, sideGenerators, spareLeafGenerators]
    rw [ite_eq_right (by decide), ← polarOn_relabel (t := negSigns) hU, swap_image_singleton,
      relabel_spareGenerators, Equiv.swap_apply_left]
    refine polarOn_congr _ (fun c hc => ?_) _
    rw [Set.mem_singleton_iff.1 hc, hs]
    rfl

/-- **The types of the interpretation with the spare clause** are those of its leaf
generators. -/
theorem points_spareInterpretation {m o : Sym} {atom : Sym → Atom} {s : Sym → Sign}
    {𝒬 : Atom → Set (List (Term Sym))} {b : Term Sym} (F : Formula Sym) :
    F.points (RecAccepts m) s
        (leafGenerators (RecAccepts m) o atom s (spareInterpretation m o 𝒬 b)) =
      F.points (RecAccepts m) s (spareLeafGenerators m s (fun a => 𝒬 (atom a)) b) :=
  congrArg (F.points (RecAccepts m) s) (funext leafGenerators_spare)

end Spare

/-! ## The leaf facts with the spare clause -/

section SpareLeaves

variable (a : Sym)

omit [DecidableEq Sym] in
theorem argsAt_signedShape {τ : Sign} {T : Set (Term Sym)} (Q : List (Term Sym)) :
    ArgsAt a τ.flip T (signedShape a τ Q) := by
  intro x hx _ hxs
  obtain ⟨t, -, ht⟩ := List.mem_map.1 hx
  cases ht
  exact absurd hxs.symm (Sign.flip_ne τ)

omit [DecidableEq Sym] in
theorem argsAt_singleton {τ : Sign} {T : Set (Term Sym)} {t : Term Sym} (ht : t ∈ T) :
    ArgsAt a τ T [.literal ⟨τ, a, t⟩] := by
  intro x hx _ _
  rw [List.mem_singleton, Item.literal.injEq] at hx
  rw [hx]
  exact ht

/-- **(L2) at a generated leaf, against a generator with the spare clause**: the generator
`Q M + rec(M) + [a^τ(b)]`, with `Q = [a^τ(t₀), a^τ(t₁), …, a^τ(t₁)]`, against the leaf part
`[a^{τ.flip}(t₀)] E` and the auxiliary clause `[a^{τ.flip}(t₁)]`, gives `E M + rec(M)`, as
without the spare clause (`leaf_generator_mark`): the spare clause takes part in no accepted
interaction, as its argument `b` is neither `t₀` nor `t₁` (`execution_add_single_of_argsAt`). -/
theorem leaf_spareGenerator_mark (m : Sym) (τ : Sign) {t₀ t₁ b : Term Sym} (h₀ : t₀.vars = [])
    (h₁ : t₁.vars = []) (hb : b.vars = []) (ht : t₀ ≠ t₁) (hb₀ : b ≠ t₀) (hb₁ : b ≠ t₁) (k : ℕ)
    {E M : Configuration Sym} (hE : E.Free {a}) (hM : M.Free Set.univ) :
    (Series.single (Configuration.mk (signedShape a τ (markShape t₀ t₁ k)) * M) 1 +
        recordSeries m M + spareClause a τ b +
        (Series.single (Configuration.mk [.literal ⟨τ.flip, a, t₀⟩] * E) 1 +
          Series.single (Configuration.mk [.literal ⟨τ.flip, a, t₁⟩]) 1)).execution {a} =
      Series.single (E * M) 1 + recordSeries m M := by
  have hT' : ∀ t ∈ ({t₀, t₁} : Set (Term Sym)), (∀ θ : ℕ → Term Sym, t.subst θ = t) ∧
      t ≠ (⟨τ, a, b⟩ : Literal Sym).arg := by
    rintro t (rfl | rfl)
    · exact ⟨fun θ => Term.subst_of_vars_eq_nil h₀ θ, Ne.symm hb₀⟩
    · exact ⟨fun θ => Term.subst_of_vars_eq_nil h₁ θ, Ne.symm hb₁⟩
  have hT : ∀ t ∈ ({t₀, t₁} : Set (Term Sym)), ∀ θ : ℕ → Term Sym, t.subst θ = t :=
    fun t ht => (hT' t ht).1
  have hrw : Series.single (Configuration.mk (signedShape a τ (markShape t₀ t₁ k)) * M) 1 +
        recordSeries m M + spareClause a τ b +
        (Series.single (Configuration.mk [.literal ⟨τ.flip, a, t₀⟩] * E) 1 +
          Series.single (Configuration.mk [.literal ⟨τ.flip, a, t₁⟩]) 1) =
      (Series.single (Configuration.mk (signedShape a τ (markShape t₀ t₁ k)) * M) 1 +
        recordSeries m M +
        (Series.single (Configuration.mk [.literal ⟨τ.flip, a, t₀⟩] * E) 1 +
          Series.single (Configuration.mk [.literal ⟨τ.flip, a, t₁⟩]) 1)) +
        Series.single (Configuration.mk [.literal ⟨τ, a, b⟩]) 1 := by
    rw [spareClause]
    abel1
  rw [hrw, execution_add_single_of_argsAt (T := {t₀, t₁}) (Set.mem_singleton a)
    (Term.subst_of_vars_eq_nil hb) hT'
    (argsAt_add (argsAt_add (argsAt_single 1 (argsAt_out_mul hT
      (argsAt_out_mk hT (argsAt_signedShape a _)) (argsAt_out_of_free
        (Configuration.free_of_free_univ hM _)))) (argsAt_recordSeries m hM))
      (argsAt_add (argsAt_single 1 (argsAt_out_mul hT
        (argsAt_out_mk hT (argsAt_singleton a (Set.mem_insert t₀ _))) (argsAt_out_of_free hE)))
        (argsAt_single 1 (argsAt_out_mk hT (argsAt_singleton a (Set.mem_insert_of_mem t₀
          (Set.mem_singleton t₁)))))))]
  exact leaf_generator_mark a m τ h₀ h₁ ht k hE hM

variable {a}

/-- **A generated leaf of `A_#^d` with the spare clause**: its generators are those of the shapes
`q_k^d` with and without the spare clause; the leaf part is `[a^{(s a).flip}(t₀)]` and the
auxiliary clause `[a^{(s a).flip}(t₁)]`, for different ground terms `t₀` and `t₁`, and the spare
clause has a ground argument `b` other than both. -/
theorem leafPart_spare_generated {m : Sym} {s : Sym → Sign} {V : Sym → Set (Series Sym)}
    {μ : Sym → Configuration Sym} {aux : Sym → Series Sym} {t₀ t₁ b : Term Sym}
    (h₀ : t₀.vars = []) (h₁ : t₁.vars = []) (hb : b.vars = []) (ht : t₀ ≠ t₁) (hb₀ : b ≠ t₀)
    (hb₁ : b ≠ t₁) (hV : V a = spareGenerators m a (s a) (Set.range (markShape t₀ t₁)) b)
    (hμ : μ a = Configuration.mk [.literal ⟨(s a).flip, a, t₀⟩])
    (haux : aux a = Series.single (Configuration.mk [.literal ⟨(s a).flip, a, t₁⟩]) 1) :
    LeafPart (RecAccepts m) s V (recordShifts m) μ aux a := by
  refine LeafPart.of_execute (fun K hK => ⟨K, hK.1, hK.2, rfl⟩)
    (hV ▸ liesOn_spareGenerators _ b) (hμ ▸ heads_literal_subset (t := flipSigns s) _)
    (haux ▸ Series.liesOn_single 1 (heads_literal_subset (t := flipSigns s) _)) fun v hv => ?_
  rw [hV] at hv
  rcases hv with ⟨Q, ⟨k, rfl⟩, M, hM, hMr, rfl⟩ | ⟨_, ⟨Q, ⟨k, rfl⟩, M, hM, hMr, rfl⟩, rfl⟩
  · refine ⟨M, ⟨hM, hMr⟩, fun E hE => ?_⟩
    rw [hμ, haux, add_assoc _ (Series.single _ 1)]
    exact leaf_generator_mark a m (s a) h₀ h₁ ht k hE hM
  · refine ⟨M, ⟨hM, hMr⟩, fun E hE => ?_⟩
    rw [hμ, haux, add_assoc _ (Series.single _ 1)]
    exact leaf_spareGenerator_mark a m (s a) h₀ h₁ hb ht hb₀ hb₁ k hE hM

/-- **A polar leaf of `A_#^d` with the spare clause**: its points are the polar of the
generators of the shapes `q_k^d` with and without the spare clause; the leaf part is a shape
`q_{k+1}^d`, with no auxiliary clause or with the spare clause. (L1) holds as the block test of
the leaf is a generator of its tests, with or without the spare clause. Without it, (L2) is part
(3) of the lemma "Records count instances" (`leaf_polar_shape`); with it, (L2) is the same lemma
for `v + [a^{(s a).flip}(b)]` (`recordsCount_single`), whose hypothesis holds as `v` passes the
generators with the spare clause. -/
theorem leafPart_spare_polar {m n : Sym} (hn : n ≠ m) {s : Sym → Sign}
    {V : Sym → Set (Series Sym)} {μ : Sym → Configuration Sym} {aux : Sym → Series Sym}
    {t₀ t₁ b : Term Sym} {k : ℕ}
    (hV : V a = polarOn (RecAccepts m) s {a}
      (spareGenerators m a (s a).flip (Set.range (markShape t₀ t₁)) b))
    (hμ : μ a = Configuration.mk (signedShape a (s a).flip (markShape t₀ t₁ k)))
    (haux : aux a = 0 ∨ aux a = spareClause a (s a).flip b) :
    LeafPart (RecAccepts m) s V (recordShifts m) μ aux a where
  generators_liesOn v hv := by
    rw [hV] at hv
    exact hv.1
  heads_main := by
    rw [hμ]
    exact (heads_signedShape_subset a _ _).trans (singleton_subset_signedOn (t := flipSigns s))
  aux_liesOn := by
    rcases haux with h | h <;> rw [h]
    · exact Series.liesOn_zero _
    · exact liesOn_spareClause (t := flipSigns s) a b
  test M hM := by
    rw [recordShifts_isShift] at hM
    rw [hV, recordShifts_record]
    have hmem : Series.single (μ a * M) 1 + aux a + recordSeries m M ∈
        spareGenerators m a (s a).flip (Set.range (markShape t₀ t₁)) b := by
      rw [hμ]
      rcases haux with h | h <;> rw [h]
      · exact Or.inl ⟨_, ⟨k, rfl⟩, M, hM.1, hM.2, by rw [add_zero]⟩
      · exact Or.inr ⟨_, ⟨_, ⟨k, rfl⟩, M, hM.1, hM.2, rfl⟩, add_right_comm _ _ _⟩
    have hgen := subset_closureOn (q := RecAccepts m)
      (liesOn_spareGenerators (m := m) (t := flipSigns s) (a := a) _ b) hmem
    rwa [closureOn, flipSigns_flipSigns] at hgen
  execute v hv := by
    rw [hV] at hv
    rcases haux with h | h
    · have hva : ∀ D : Configuration Sym, v D ≠ 0 → ∀ p ∈ D.heads,
          p = ((s a).flip.flip, a) := by
        intro D hD p hp
        obtain ⟨hp2, hp1⟩ := hv.1 D hD hp
        rw [Set.mem_singleton_iff] at hp2
        rw [Sign.flip_flip]
        exact Prod.ext (hp1.trans (congrArg s hp2)) hp2
      have htest : ∀ M : Configuration Sym, M.Free Set.univ → M.RecordFree m →
          RecAccepts m ((v + Series.single (Configuration.mk
            (signedShape a (s a).flip (markShape t₀ t₁ k)) * M) 1 +
              recordSeries m M).execution {a}) := by
        intro M hM hMr
        have := hv.2 _ (Or.inl ⟨_, ⟨k, rfl⟩, M, hM, hMr, rfl⟩)
        rwa [add_comm, ← add_assoc] at this
      obtain ⟨L, hL, hLr, hE⟩ := leaf_polar_shape a hn (s a).flip _ hva htest
      refine ⟨L, ⟨hL, hLr⟩, fun E hE' => ?_⟩
      rw [hμ, h, add_zero, recordShifts_record]
      exact hE E hE'
    · obtain ⟨L, hL, hLr, -, hE⟩ := recordsCount_single hn (v + spareClause a (s a).flip b)
        (Configuration.mk (signedShape a (s a).flip (markShape t₀ t₁ k))) {a} fun M hM => by
          have hM' : M.Free Set.univ ∧ M.RecordFree m := by
            rcases hM with rfl | rfl
            · exact ⟨Configuration.free_one _, Configuration.recordFree_one m⟩
            · exact ⟨shift_free n, shift_recordFree hn⟩
          have := hv.2 _ (Or.inr ⟨_, ⟨_, ⟨k, rfl⟩, M, hM'.1, hM'.2, rfl⟩, rfl⟩)
          convert this using 2
          beta_reduce
          abel1
      refine ⟨L, ⟨hL, hLr⟩, fun E hE' => ?_⟩
      rw [hμ, h, recordShifts_record, add_right_comm, hE E hE', mul_comm]

end SpareLeaves

/-! ## Recorded block tests with the spare clause -/

section SpareTests

variable {Atom : Type v}

/-- **The auxiliary clauses with the spare clause**: those of the leaf parts (`kindAux`), plus the
spare clause `[a^{(s a).flip}(b)]` at the leaves of `S`. -/
noncomputable def spareAux (s : Sym → Sign) (κ : Sym → LeafKind Sym) (b : Term Sym)
    (S : Finset Sym) (a : Sym) : Series Sym :=
  kindAux s κ a + if a ∈ S then spareClause a (s a).flip b else 0

theorem spareAux_empty (s : Sym → Sign) (κ : Sym → LeafKind Sym) (b : Term Sym) :
    spareAux s κ b ∅ = kindAux s κ := by
  funext a
  rw [spareAux, ite_eq_right (Finset.notMem_empty a), add_zero]

/-- **The leaves of `A_#^d` with the spare clause**: the leaf parts of `A_#^d` (`countKind`),
with the spare clause as the auxiliary clause at the leaves of `S`, which have the sign `-`,
satisfy (L1) and (L2), when the marks and `b` are terms without variables with `d α ≠ n`,
`b ≠ n` and `b ≠ d α` for every atom `α`. -/
theorem leafPart_spare {m n : Sym} (hn : n ≠ m) (s : Sym → Sign) {d : Atom → Term Sym}
    (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) {b : Term Sym}
    (hb : b.vars = [] ∧ b ≠ .symbol n ∧ ∀ α, b ≠ d α) (atom : Sym → Atom) (k : Sym → ℕ)
    {S : Finset Sym} (hS : ∀ a ∈ S, s a = .neg) (a : Sym) :
    LeafPart (RecAccepts m) s
      (spareLeafGenerators m s (fun a => Set.range (markShape (d (atom a)) (.symbol n))) b)
      (recordShifts m) (kindMain s (countKind s d atom n k))
      (spareAux s (countKind s d atom n k) b S) a := by
  cases hs : s a with
  | pos =>
    have ha : a ∉ S := fun h => by rw [hS a h] at hs; cases hs
    refine leafPart_spare_generated (t₀ := d (atom a)) (t₁ := .symbol n) (b := b) (hd _).1 rfl
      hb.1 (hd _).2 (hb.2.2 _) hb.2.1 ?_ ?_ ?_
    · rw [spareLeafGenerators, ite_eq_left hs, hs]
    · unfold kindMain
      rw [countKind_of_pos hs]
    · rw [spareAux, ite_eq_right ha, add_zero, kindAux_countKind_of_pos hs]
  | neg =>
    refine leafPart_spare_polar hn (t₀ := d (atom a)) (t₁ := .symbol n) (b := b) (k := k a) ?_ ?_
      ?_
    · rw [spareLeafGenerators, ite_eq_right (fun h => by rw [hs] at h; cases h), hs]
      rfl
    · unfold kindMain
      rw [countKind_of_neg hs]
    · have hk : kindAux s (countKind s d atom n k) a = 0 := by
        unfold kindAux
        rw [countKind_of_neg hs]
      rw [spareAux, hk, zero_add]
      by_cases ha : a ∈ S
      · exact Or.inr (ite_eq_left ha)
      · exact Or.inl (ite_eq_right ha)

/-- **Recorded block tests with the spare clause, part (1)**: the lemma "Recorded block tests"
(LOG-153), being placed in Paper III (Logic) Section 5.6 (label `proofs:lem:rec-blocks`),
part (1), for the interpretation `A_#^d` with the spare clause, at the leaf parts of `A_#^d` with
the spare clause `[a_j^+(b)]` as `aux^j` at the leaves `j` of `S`, which have the sign `-`: the
sum of the recorded block tests is a test of `F`. -/
theorem spareBlockTests_mem_tests {m n : Sym} (hn : n ≠ m) (s : Sym → Sign)
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) {b : Term Sym}
    (hb : b.vars = [] ∧ b ≠ .symbol n ∧ ∀ α, b ≠ d α) (atom : Sym → Atom) (k : Sym → ℕ)
    {S : Finset Sym} (hS : ∀ a ∈ S, s a = .neg) {F : Formula Sym} (w : Switching F)
    (hF : F.DistinctLeaves) {M : Finset Sym → Configuration Sym}
    (hM : ∀ c ∈ w.blocks, (M c).Free Set.univ ∧ (M c).RecordFree m) :
    blockTests (recordShifts m) (kindMain s (countKind s d atom n k))
        (spareAux s (countKind s d atom n k) b S) M w.blocks ∈
      F.tests (RecAccepts m) s
        (spareLeafGenerators m s (fun a => Set.range (markShape (d (atom a)) (.symbol n))) b) :=
  blockTests_mem_tests w hF (fun a _ => leafPart_spare hn s hd hb atom k hS a) hM

/-- **The points of `A_#^d` with the spare clause are count points** (`CountPoint`): without
spare clauses (`S = ∅`, `spareAux_empty`), the recorded block tests of the leaf parts of `A_#^d`
are tests of `F` in `A_#^d` with the spare clause (`spareBlockTests_mem_tests`), for all counts,
so its points pass them (`passesBlockTests_of_tests`). -/
theorem countPoint_spare {m n : Sym} (hn : n ≠ m) (s : Sym → Sign) {d : Atom → Term Sym}
    (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) {b : Term Sym}
    (hb : b.vars = [] ∧ b ≠ .symbol n ∧ ∀ α, b ≠ d α) (atom : Sym → Atom) {F : Formula Sym}
    (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s
      (spareLeafGenerators m s (fun a => Set.range (markShape (d (atom a)) (.symbol n))) b)) :
    CountPoint m n s d atom F u := fun k =>
  passesBlockTests_of_tests hn s (fun w _ hM => by
    have h := spareBlockTests_mem_tests hn s hd hb atom k (S := ∅)
      (fun a h => absurd h (Finset.notMem_empty a)) w hF hM
    rwa [spareAux_empty] at h) hu

/-- The auxiliary clauses of a block with the spare clause at `j` only: those without it, plus
the spare clause if `j` is in the block. -/
theorem sum_spareAux (s : Sym → Sign) (κ : Sym → LeafKind Sym) (b : Term Sym) (j : Sym)
    (c : Finset Sym) : ∑ i ∈ c, spareAux s κ b {j} i =
      ∑ i ∈ c, kindAux s κ i + if j ∈ c then spareClause j (s j).flip b else 0 := by
  simp only [spareAux, Finset.mem_singleton, Finset.sum_add_distrib, Finset.sum_ite_eq']

/-- **The spare clause at one leaf adds the spare clause to the block tests**: with the spare
clause at a leaf `j` only, which lies in one block, `θ' = θ + [j^{(s j).flip}(b)]`. -/
theorem blockTests_spareAux_singleton {F : Formula Sym} (w : Switching F)
    (hF : F.DistinctLeaves) {j : Sym} (hj : j ∈ F.leaves) (S : Shifts Sym)
    (μ : Sym → Configuration Sym) (s : Sym → Sign) (κ : Sym → LeafKind Sym) (b : Term Sym)
    (M : Finset Sym → Configuration Sym) :
    blockTests S μ (spareAux s κ b {j}) M w.blocks =
      blockTests S μ (kindAux s κ) M w.blocks + spareClause j (s j).flip b := by
  obtain ⟨c, hc, hjc⟩ := Switching.exists_mem_blocks w hj
  have hwf := w.wellFormed hF
  have h : ∀ c' ∈ w.blocks, blockTest S μ (spareAux s κ b {j}) (M c') c' =
      blockTest S μ (kindAux s κ) (M c') c' +
        if j ∈ c' then spareClause j (s j).flip b else 0 := by
    intro c' _
    rw [blockTest, blockTest, sum_spareAux]
    abel
  have hrest : ∀ c' ∈ w.blocks, c' ≠ c →
      (if j ∈ c' then spareClause j (s j).flip b else 0) = 0 :=
    fun c' hc' hne => ite_eq_right fun hj' =>
      Finset.disjoint_left.1 (hwf.disjoint c' hc' c hc hne) hj' hjc
  rw [blockTests, blockTests, Finset.sum_congr rfl h, Finset.sum_add_distrib,
    Finset.sum_eq_single c hrest (fun h' => absurd hc h'), ite_eq_left hjc]

end SpareTests

/-! ## The class of a clause with one literal and the spare clause -/

section SpareClass

/-- **The class of a clause with one literal and the spare clause**: if `σ` has a clause `E` whose
only literal is `j^τ(y)`, once, at a symbol `j` of `R`, then adding the clause `[j^{τ.flip}(t)]`
adds a series `c ≠ 0` to the execution: the classes of `σ + [j^{τ.flip}(t)]` are those of `σ`,
and those with an instance of the new clause (`execution_sum_apply`), among them the class of
`E` and the new clause linked at `j`, which is accepted (`capped_accepted`) and has a positive
weight. -/
theorem exists_execution_add_spare {σ : Series Sym} {R : Set Sym} {E : Configuration Sym}
    (hE : σ E ≠ 0) {j : Sym} (hj : j ∈ R) {τ : Sign} {y : ℕ} (hcount : E.literalCount j = 1)
    (hlit : ∀ x : Literal Sym, Item.literal x ∈ Configuration.out E ↔ x = ⟨τ, j, .var y⟩)
    (t : Term Sym) :
    ∃ c : Series Sym, c ≠ 0 ∧ (σ + spareClause j τ.flip t).execution R = σ.execution R + c := by
  classical
  let Q : Programme Sym PUnit.{u + 1} := ⟨fun _ => [.literal ⟨τ.flip, j, t⟩], fun _ => 1⟩
  have hPQ := Programme.sum_presents (Series.clauseProgramme_presents σ)
    (Programme.series_of_unique Q)
  set P := σ.clauseProgramme.sum Q
  refine ⟨fun D => ∑' κ : {κ : Execution P.clause (· ∈ R) .closed //
      (Execution.rep P.clause (· ∈ R) .closed κ).instances.countP Sum.isRight ≠ 0 ∧
        P.residual R κ = D}, P.classWeight R κ, ?_, ?_⟩
  · have hc1 : countAt j (Configuration.out E) ≤ 1 := by
      rw [← Configuration.literalCount_eq_countAt_out, hcount]
    have hfresh : ∀ (q : ℕ) (a : Literal Sym), (P.clause (Sum.inl ⟨E, hE⟩))[q]? =
        some (.literal a) → ∃ x, a.arg = .var x ∧ ∀ (q' : ℕ) (b : Literal Sym),
          (P.clause (Sum.inl ⟨E, hE⟩))[q']? = some (.literal b) → q' ≠ q →
            Term.Absent x b.arg := by
      intro q a hq
      have ha := (hlit a).1 (List.mem_of_getElem? hq)
      refine ⟨y, by rw [ha], fun q' b hq' hne => absurd ?_ hne⟩
      have hb := (hlit b).1 (List.mem_of_getElem? hq')
      exact eq_of_countAt_le_one hc1 hq' (by rw [hb]) hq (by rw [ha])
    have hcap : ∀ (q : ℕ) (a : Literal Sym), (P.clause (Sum.inl ⟨E, hE⟩))[q]? =
        some (.literal a) → ∃ b : Literal Sym,
          P.clause ((fun _ => Sum.inr PUnit.unit) q) = [.literal b] ∧ a.sign ≠ b.sign ∧
            a.symbol = b.symbol := by
      intro q a hq
      rw [(hlit a).1 (List.mem_of_getElem? hq)]
      exact ⟨⟨τ.flip, j, t⟩, rfl, (Sign.flip_ne τ).symm, rfl⟩
    have hA : ∀ (q : ℕ) (a : Literal Sym), (P.clause (Sum.inl ⟨E, hE⟩))[q]? =
        some (.literal a) → a.symbol ∈ R := by
      intro q a hq
      rw [(hlit a).1 (List.mem_of_getElem? hq)]
      exact hj
    have hacc := Interaction.capped_accepted (P := P.clause) (e := Sum.inl ⟨E, hE⟩)
      (cap := fun _ => Sum.inr PUnit.unit) (A := (· ∈ R)) .closed hfresh hcap hA
    set κ₀ := Execution.mk P.clause (· ∈ R) .closed _ hacc
    have hcount₀ : (Execution.rep P.clause (· ∈ R) .closed κ₀).instances.countP
        Sum.isRight ≠ 0 := by
      rw [countP_rep]
      obtain ⟨q, hq⟩ : ∃ q, q ∈ Interaction.literalPositions (Configuration.out E) := by
        have hx : Item.literal (⟨τ, j, .var y⟩ : Literal Sym) ∈ Configuration.out E :=
          (hlit _).2 rfl
        obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hx
        exact ⟨q, Interaction.mem_literalPositions.2 ⟨_, hq⟩⟩
      refine (List.countP_pos_iff.2 ⟨Sum.inr PUnit.unit, ?_, rfl⟩).ne'
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨q, hq, rfl⟩)
    have hw : P.classWeight R κ₀ ≠ 0 := by
      rw [Programme.classWeight_mk, groupoidWeight, interactionWeight]
      refine (ENNReal.div_pos ?_ (ENNReal.natCast_ne_top _)).ne'
      refine List.prod_ne_zero fun h0 => ?_
      obtain ⟨i, -, hi⟩ := List.mem_map.1 h0
      cases i with
      | inl E' => exact E'.2 hi
      | inr _ => exact one_ne_zero hi
    intro hc
    exact hw (tsum_eq_zero_iff.1 (congrFun hc (P.residual R κ₀)) ⟨κ₀, hcount₀, rfl⟩)
  · funext D
    rw [spareClause, ← hPQ.execution_eq R, execution_sum_apply,
      (Series.clauseProgramme_presents σ).execution_eq R]
    rfl

end SpareClass

end Contraction.AtOne
