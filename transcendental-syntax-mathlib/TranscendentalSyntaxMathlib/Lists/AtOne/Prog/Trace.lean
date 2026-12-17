import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Calculus

/-!
# Execution is a trace

Paper III (Logic) at main bf83d994, Proposition 2.11 (LOG-011), part (1): the trace of
`f : R ⊗ Q → S ⊗ Q'`, where `Q'` is a relabelled copy of `Q`, is `Tr^Q(f) = (ρf)_Q`, where `ρ`
merges `Q'` into `Q`. The proof in the paper composes the canonical trace of the compact closed
category `Prog` and reads it off by staging and the identity law; this module does the same, in
two parts.

**The canonical trace is execution with feedback wires, in every model of the rules.** The
canonical trace of a compact closed category (Joyal, Street and Verity) is
`Tr(f) = ρ_S ∘ (S ⊗ ε) ∘ (S ⊗ β) ∘ α ∘ (f ⊗ Q*) ∘ α⁻¹ ∘ (R ⊗ η) ∘ ρ_R⁻¹` (`Prog.trace`, with
Mathlib's right dual `Q*`). For every family of series that satisfies the rules of execution
(`Contraction.Logic.ExecutionRules`), placed in `(R ⊕ S) ⊕ (Q ⊕ Q)`, the trace of `f` is the
execution, on both copies of `Q`, of `f` beside one wire from each output `q` to the input `q`
(`Prog.relabel_inl_trace`). The first half of the trace bends `f`, its input `Q` moved to the
output `Q*` (`Prog.traceIn_comp_whiskerRight_series`): the wires of `η` and of the identity of
`Q*` compose to wires (`ExecutionRules.execute_bend`), and the identity law relabels, in the form
where the relabelled symbols are given by an injection
(`ExecutionRules.execute_relabel_add_wires_of_embedding`). The second half relabels the output
`S` and leaves the wires of `ε` (`ExecutionRules.execute_out`). These statements speak of the
class only; by their content they belong beside it, in `ExecutionRules/`.

**At 1, the feedback wires merge.** For the series at 1, the identity law holds along any map of
the symbols of literals, merging ones included (`SortedSeries.execute_add_wires_merge`, from the
package's `Series.execution_add_wires`). Executing the outputs `Q'` first therefore merges them
into the inputs `Q`, and the trace of `f` in the category of the series at 1 is `(ρf)_Q`
(`CalculusProg.mapHeads_inl_trace`), for every interface `Q`, whatever its signs. The class
cannot state this step: it relabels along injections only.

**Not here.** That the canonical trace satisfies the axioms of a trace is a theorem about all
compact closed categories (Joyal, Street and Verity); Mathlib has no traced monoidal categories,
and it is not proved here. Nor are Proposition 2.11(2), executions as traces of the series with
their positive literals moved to a copy, and (3), `Prog ≅ Int(Prog⁺)`.

Core declarations used: `Sign`, `Sign.flip`, `Literal`, `Item.literal`, `Term.var`. Package
declarations used: from `ExecutionRules/`, the class `Contraction.Logic.ExecutionRules` with its
fields `relabel`, `relabel_relabel`, `relabel_congr`, `relabel_injective`, `relabel_execute`,
`HasLiteral`, `hasLiteral_relabel`, `NoLiteralOn`, `execute` and `wire`, and
`Contraction.Logic.signedWire`, `Contraction.Logic.signedWire_flip`,
`Contraction.Logic.sumElimEmbedding`, `ExecutionRules.execute_relabel_add_wires`,
`ExecutionRules.execute_wires_add_wires`, `ExecutionRules.execute_execute`,
`ExecutionRules.execute_add_of_noLiteralOn`, `ExecutionRules.execute_add_of_noLiteralOn'`,
`ExecutionRules.noLiteralOn_sum_signedWire`, `ExecutionRules.noLiteralOn_relabel`,
`ExecutionRules.relabel_signedWire`, `Prog`, `Prog.Hom`, `Prog.comp_def`,
`Prog.relabel_inl_comp`, `Prog.compSeries`, `Prog.leftIn`, `Prog.rightIn`, `Prog.wires`,
`Prog.wireSeries`, `Prog.wiresIso_hom`, `Prog.id_eq_wires`, `Prog.tensorHom_series`,
`Prog.whiskerLeft_def`, `Prog.whiskerRight_def`, `Prog.associator_hom_def`,
`Prog.associator_inv_def`, `Prog.rightUnitor_hom_def`, `Prog.rightUnitor_inv_def`,
`Prog.braiding_def`, `Prog.wires_comp_series`, `Prog.comp_wires_series`, `Prog.dual`,
`Prog.Pairing.toDual`, `Prog.coevaluation`, `Prog.evaluation`, `Prog.coevaluation_series`,
`Prog.evaluation_series`; from `Lists/AtOne/`, `Configuration.mk`, `Configuration.heads`,
`Configuration.relabel`, `Series.single`, `wire`, `Series.wires`, `Series.execution_add_wires`,
`mk_eq_mk_of_perm`; from `Lists/AtOne/Prog/`, `Series.pushforward`,
`Series.pushforward_congr`, `Configuration.relabel_eq_mapSymbols`,
`Configuration.mapSymbols_congr`, `Series.sum_single_apply`, `SortedSeries`,
`SortedSeries.sorted`, `SortedSeries.HasLiteral`, `SortedSeries.not_hasLiteral_zero`,
`SortedSeries.hasLiteral_mapHeads`, `SortedSeries.mapHeads`, `SortedSeries.mapHeads_val`,
`SortedSeries.mapHeads_comp`, `SortedSeries.mapHeads_injective`,
`SortedSeries.mapHeads_execute`, `SortedSeries.wire`, `SortedSeries.wireConfiguration`,
`SortedSeries.execute`, `SortedSeries.execute_val`, `SortedSeries.execute_add_execute`,
`SortedSeries.executionRules`, `CalculusProg`.
-/

namespace Contraction.Logic

open CategoryTheory MonoidalCategory Function
open TranscendentalSyntax (Sign)

universe u v

namespace ExecutionRules

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]

/-- **The identity law, for symbols given by an injection**: the symbols `j t` of `σ`, whose
literals have the signs `s t`, relabelled into `Ω` along `k`, are passed on by the wires of the
signs `s` to fresh symbols `k' t`. Executing them relabels `σ` along any `e` that sends `j t` to
`k' t` and agrees with `k` elsewhere. This is `execute_relabel_add_wires` with `Y` split into
the range of `j` and the rest. -/
theorem execute_relabel_add_wires_of_embedding {Y T Ω : Type u} [Fintype T] (σ : Series Y)
    (s : T → Sign) (j : T ↪ Y) (hs : ∀ t s', HasLiteral σ (j t) s' → s' = s t) (k : Y ↪ Ω)
    (k' : T ↪ Ω) (hk : ∀ y t, k y ≠ k' t) (e : Y ↪ Ω) (he : ∀ t, e (j t) = k' t)
    (he' : ∀ y, y ∉ Set.range j → e y = k y) :
    execute (Set.range fun t => k (j t))
        (relabel k σ + ∑ t, signedWire wire (s t) (k (j t)) (k' t)) = relabel e σ := by
  classical
  let g : {y // y ∉ Set.range j} ⊕ T ≃ Y :=
    (Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.ofInjective j j.injective)
      (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range j)))
  have hg : ∀ t, g (Sum.inr t) = j t := fun _ => rfl
  let σ' : Series ({y // y ∉ Set.range j} ⊕ T) := relabel g.symm.toEmbedding σ
  have hσ' : relabel (g.toEmbedding.trans k) σ' = relabel k σ := by
    rw [relabel_relabel]
    exact relabel_congr (fun y => by simp) σ
  have hs' : ∀ t s', HasLiteral σ' (Sum.inr t) s' → s' = s t := fun t s' h => by
    obtain ⟨y, hy, h⟩ := (hasLiteral_relabel _).1 h
    have : y = j t := by rw [← hg, ← hy]; simp
    subst this
    exact hs t s' h
  have h := execute_relabel_add_wires σ' s hs' (g.toEmbedding.trans k) k'
    fun x t => hk (g x) t
  simp only [Embedding.trans_apply, Equiv.coe_toEmbedding, hg, hσ'] at h
  rw [h, relabel_relabel]
  refine relabel_congr (fun y => ?_) σ
  obtain ⟨z, rfl⟩ := g.surjective y
  simp only [Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rcases z with x | t
  · exact (he' _ x.2).symm
  · exact (he t).symm

/-- **Bending, in the wire calculus.** The symbols `j t` of `σ`, for `t` in `TR ⊕ TQ`, carry
literals of the signs opposite to `sR` and `sQ`. Placed in `Ω` along `k`, `σ` meets the wires
from `x` to its symbols `j (inl t)`, the wires from `b` to its symbols `j (inr t)`, and the wires
from `b` to `a`, read backwards. Executing `b` and the symbols `j t` composes the wires through
`b` (wires compose to wires) and then relabels `j (inl t)` to `x t` and `j (inr t)` to `a t` (the
identity law). -/
theorem execute_bend {Y TR TQ Ω : Type u} [Fintype TR] [Fintype TQ] (σ : Series Y)
    (sR : TR → Sign) (sQ : TQ → Sign) (j : TR ⊕ TQ ↪ Y)
    (hs : ∀ t s', HasLiteral σ (j t) s' → s' = (Sum.elim sR sQ t).flip)
    (k : Y ↪ Ω) (x : TR ↪ Ω) (a b : TQ ↪ Ω)
    (hkx : ∀ y t, k y ≠ x t) (hka : ∀ y t, k y ≠ a t) (hkb : ∀ y t, k y ≠ b t)
    (hxa : ∀ t t', x t ≠ a t') (hxb : ∀ t t', x t ≠ b t') (hab : ∀ t t', a t ≠ b t')
    (e : Y ↪ Ω) (he₁ : ∀ t, e (j (Sum.inl t)) = x t) (he₂ : ∀ t, e (j (Sum.inr t)) = a t)
    (he₃ : ∀ y, y ∉ Set.range j → e y = k y) :
    execute (Set.range b ∪ Set.range fun t => k (j t))
      ((∑ t, signedWire wire (sR t) (x t) (k (j (Sum.inl t))) +
          ∑ t, signedWire wire (sQ t) (b t) (k (j (Sum.inr t)))) +
        (relabel k σ + ∑ t, signedWire wire (sQ t).flip (b t) (a t))) =
      relabel e σ := by
  have hbc : ∀ t t', b t ≠ (Embedding.inr.trans j).trans k t' := fun t t' h => hkb _ t h.symm
  have hac : ∀ t t', a t ≠ (Embedding.inr.trans j).trans k t' := fun t t' h => hka _ t h.symm
  have hW := execute_wires_add_wires (Series := Series) sQ a b ((Embedding.inr.trans j).trans k)
    (fun t t' => hab t t') hac hbc
  simp only [Embedding.trans_apply, Embedding.inr_apply] at hW
  have hb : NoLiteralOn ((∑ t, signedWire wire (sR t) (x t) (k (j (Sum.inl t))) : Series Ω) +
      relabel k σ) (Set.range b) :=
    (noLiteralOn_sum_signedWire (R := Set.range b) sR x (fun t => k (j (Sum.inl t)))
      (fun t ⟨t', h⟩ => hxb t t' h.symm) (fun t ⟨t', h⟩ => hkb _ t' h.symm)).add
      (noLiteralOn_relabel fun y _ _ ⟨t', h⟩ => hkb y t' h.symm)
  rw [← execute_execute, Finset.sum_congr rfl fun t _ => signedWire_flip wire (sQ t) (a t) (b t),
    show ∀ A B C D : Series Ω, (A + B) + (C + D) = (A + C) + (D + B) from fun A B C D => by abel,
    execute_add_of_noLiteralOn _ _ hb, hW, add_comm _ (relabel k σ), add_assoc]
  have hk' : ∀ (t : TR) (t' : TQ), x t ≠ a t' := hxa
  have hlaw := execute_relabel_add_wires_of_embedding σ (fun t => (Sum.elim sR sQ t).flip) j hs k
    (sumElimEmbedding x a hk') (fun y t => by rcases t with t | t; exacts [hkx y t, hka y t]) e
    (fun t => by rcases t with t | t; exacts [he₁ t, he₂ t]) he₃
  rw [Fintype.sum_sum_type] at hlaw
  simp only [Sum.elim_inl, Sum.elim_inr, sumElimEmbedding_apply, signedWire_flip] at hlaw
  exact hlaw

/-- **The second half of the trace, in the wire calculus.** The symbols `jS t` of `σ` carry
literals of the signs `sS t`. Placed in `Ω` along `k`, `σ` meets the wires from its symbols
`jS t` to fresh symbols `y t`, and further wires between `c` and `d`. Executing the symbols
`jS t`, and then `c` and `d`, is executing `c` and `d` on `σ` with `jS t` relabelled to `y t`
(the identity law). -/
theorem execute_out {Y TS TQ Ω : Type u} [Fintype TS] [Fintype TQ] (σ : Series Y)
    (sS : TS → Sign) (sQ : TQ → Sign) (jS : TS ↪ Y)
    (hs : ∀ t s', HasLiteral σ (jS t) s' → s' = sS t) (k : Y ↪ Ω) (y : TS ↪ Ω) (c d : TQ ↪ Ω)
    (hky : ∀ z t, k z ≠ y t)
    (hcS : ∀ t t', c t ≠ k (jS t')) (hdS : ∀ t t', d t ≠ k (jS t'))
    (e : Y ↪ Ω) (he₁ : ∀ t, e (jS t) = y t) (he₂ : ∀ z, z ∉ Set.range jS → e z = k z) :
    execute ((Set.range fun t => k (jS t)) ∪ (Set.range c ∪ Set.range d))
        (relabel k σ + (∑ t, signedWire wire (sS t) (k (jS t)) (y t) +
          ∑ t, signedWire wire (sQ t) (c t) (d t))) =
      execute (Set.range c ∪ Set.range d)
        (relabel e σ + ∑ t, signedWire wire (sQ t) (c t) (d t)) := by
  have hQ : NoLiteralOn (∑ t, signedWire wire (sQ t) (c t) (d t) : Series Ω)
      (Set.range fun t => k (jS t)) :=
    noLiteralOn_sum_signedWire (R := Set.range fun t => k (jS t)) sQ c d
      (fun t ⟨t', h⟩ => hcS t t' h.symm) (fun t ⟨t', h⟩ => hdS t t' h.symm)
  rw [← execute_execute, ← add_assoc, execute_add_of_noLiteralOn' _ _ hQ,
    execute_relabel_add_wires_of_embedding σ sS jS hs k y hky e he₁ he₂]

end ExecutionRules

namespace Prog

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]
variable {R S Q : Prog Series}

open ExecutionRules

/-- The unit `η : I → Q ⊗ Q*` of the right dual is the coevaluation of the pairing of `Q` with
`Q*`. -/
theorem coevaluation_toDual (Q : Prog Series) : η_ Q Qᘁ = coevaluation (Pairing.toDual Q) := rfl

/-- The counit `ε : Q* ⊗ Q → I` of the right dual is the evaluation of the pairing of `Q` with
`Q*`. -/
theorem evaluation_toDual (Q : Prog Series) : ε_ Q Qᘁ = evaluation (Pairing.toDual Q) := rfl

/-- The first half of the canonical trace: `R ≅ R ⊗ I → R ⊗ (Q ⊗ Q*) ≅ (R ⊗ Q) ⊗ Q*`. -/
noncomputable def traceIn (R Q : Prog Series) : R ⟶ (R ⊗ Q) ⊗ Qᘁ :=
  (ρ_ R).inv ≫ R ◁ η_ Q Qᘁ ≫ (α_ R Q Qᘁ).inv

/-- The second half of the canonical trace:
`(S ⊗ Q) ⊗ Q* ≅ S ⊗ (Q ⊗ Q*) → S ⊗ (Q* ⊗ Q) → S ⊗ I ≅ S`. -/
noncomputable def traceOut (S Q : Prog Series) : (S ⊗ Q) ⊗ Qᘁ ⟶ S :=
  (α_ S Q Qᘁ).hom ≫ S ◁ ((β_ Q Qᘁ).hom ≫ ε_ Q Qᘁ) ≫ (ρ_ S).hom

/-- The first half of the trace is the wires of `R`, from `R` to its copy, beside the wires of
`η`, from `Q*` to `Q`. -/
theorem traceIn_series (R Q : Prog Series) : (traceIn R Q).series =
    (∑ r, signedWire wire (R.sign r) (Sum.inl r) (Sum.inr (Sum.inl (Sum.inl r))) :
        Series (R.ports ⊕ ((R ⊗ Q) ⊗ Qᘁ).ports)) +
      (∑ q, signedWire wire (Q.sign q) (Sum.inr (Sum.inr q)) (Sum.inr (Sum.inl (Sum.inr q))) :
        Series (R.ports ⊕ ((R ⊗ Q) ⊗ Qᘁ).ports)) := by
  unfold traceIn
  rw [rightUnitor_inv_def, associator_inv_def, wires_comp_series, comp_wires_series,
    whiskerLeft_def, tensorHom_series, id_eq_wires, coevaluation_toDual, coevaluation_series]
  simp only [wires, wireSeries, map_add, map_sum, relabel_signedWire]
  rfl

/-- The second half of the trace is the wires of `S`, from the copy of `S` to `S`, beside the
wires of `ε` after the symmetry, from `Q` to `Q*`. -/
theorem traceOut_series (S Q : Prog Series) : (traceOut S Q).series =
    (∑ s, signedWire wire (S.sign s) (Sum.inl (Sum.inl (Sum.inl s))) (Sum.inr s) :
        Series (((S ⊗ Q) ⊗ Qᘁ).ports ⊕ S.ports)) +
      (∑ q, signedWire wire (Q.sign q) (Sum.inl (Sum.inl (Sum.inr q))) (Sum.inl (Sum.inr q)) :
        Series (((S ⊗ Q) ⊗ Qᘁ).ports ⊕ S.ports)) := by
  unfold traceOut
  rw [rightUnitor_hom_def, associator_hom_def, wires_comp_series, comp_wires_series,
    whiskerLeft_def, braiding_def, wiresIso_hom, tensorHom_series, wires_comp_series,
    evaluation_toDual, evaluation_series, id_eq_wires]
  simp only [wires, wireSeries, map_add, map_sum, relabel_signedWire]
  rfl

/-- **Bending** `f : R ⊗ Q → S ⊗ Q`: its input `Q` moved to the output, as `Q*`, in
`R → (S ⊗ Q) ⊗ Q*`. -/
def bendEmbedding (R S Q : Prog Series) :
    (R ⊗ Q).ports ⊕ (S ⊗ Q).ports ↪ R.ports ⊕ ((S ⊗ Q) ⊗ Qᘁ).ports where
  toFun
    | Sum.inl (Sum.inl r) => Sum.inl r
    | Sum.inl (Sum.inr q) => Sum.inr (Sum.inr q)
    | Sum.inr (Sum.inl s) => Sum.inr (Sum.inl (Sum.inl s))
    | Sum.inr (Sum.inr q) => Sum.inr (Sum.inl (Sum.inr q))
  inj' := by
    rintro ((r | q) | (s | q)) ((r' | q') | (s' | q')) h <;> cases h <;> rfl

/-- **The first half of the trace bends `f`**: `traceIn R Q ≫ f ▷ Q*` is `f` with its input `Q`
moved to the output `Q*`. The wires of `R` relabel the input `R` of `f` (the identity law), and
the wires of `η` and of the identity of `Q*` compose to wires from the output `Q*` to the input
`Q` of `f`, which relabel it in turn. -/
theorem traceIn_comp_whiskerRight_series (f : R ⊗ Q ⟶ S ⊗ Q) :
    (traceIn R Q ≫ f ▷ Qᘁ).series = relabel (bendEmbedding R S Q) f.series := by
  let x : R.ports ↪ (R.ports ⊕ ((S ⊗ Q) ⊗ Qᘁ).ports) ⊕ ((R ⊗ Q) ⊗ Qᘁ).ports :=
    ⟨fun r => Sum.inl (Sum.inl r), fun _ _ h => by cases h; rfl⟩
  let a : Q.ports ↪ (R.ports ⊕ ((S ⊗ Q) ⊗ Qᘁ).ports) ⊕ ((R ⊗ Q) ⊗ Qᘁ).ports :=
    ⟨fun q => Sum.inl (Sum.inr (Sum.inr q)), fun _ _ h => by cases h; rfl⟩
  let b : Q.ports ↪ (R.ports ⊕ ((S ⊗ Q) ⊗ Qᘁ).ports) ⊕ ((R ⊗ Q) ⊗ Qᘁ).ports :=
    ⟨fun q => Sum.inr (Sum.inr q), fun _ _ h => by cases h; rfl⟩
  let j : R.ports ⊕ Q.ports ↪ (R ⊗ Q).ports ⊕ (S ⊗ Q).ports := Embedding.inl
  let k := (Embedding.inl.sumMap Embedding.inl).trans
    (rightIn R ((R ⊗ Q) ⊗ Qᘁ) ((S ⊗ Q) ⊗ Qᘁ))
  apply relabel_injective (Embedding.inl : R.ports ⊕ ((S ⊗ Q) ⊗ Qᘁ).ports ↪
    (R.ports ⊕ ((S ⊗ Q) ⊗ Qᘁ).ports) ⊕ ((R ⊗ Q) ⊗ Qᘁ).ports)
  rw [comp_def, relabel_inl_comp, compSeries, traceIn_series, whiskerRight_def,
    tensorHom_series, id_eq_wires, relabel_relabel]
  simp only [wires, wireSeries, map_add, map_sum, relabel_signedWire, relabel_relabel]
  have hrange : (Set.range Sum.inr : Set ((R.ports ⊕ ((S ⊗ Q) ⊗ Qᘁ).ports) ⊕
      ((R ⊗ Q) ⊗ Qᘁ).ports)) = Set.range b ∪ Set.range fun t => k (j t) := by
    ext z
    constructor
    · rintro ⟨t | q, rfl⟩
      · exact .inr ⟨t, rfl⟩
      · exact .inl ⟨q, rfl⟩
    · rintro (⟨q, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  rw [hrange]
  exact execute_bend f.series R.sign Q.sign j (fun t s' h => f.liesOn _ _ h) k x a b
    (by rintro ((r | q) | (s | q)) t h <;> cases h)
    (by rintro ((r | q) | (s | q)) t h <;> cases h)
    (by rintro ((r | q) | (s | q)) t h <;> cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    ((bendEmbedding R S Q).trans Embedding.inl) (fun _ => rfl) (fun _ => rfl)
    (by
      rintro ((r | q) | (s | q)) h
      · exact (h ⟨_, rfl⟩).elim
      · exact (h ⟨_, rfl⟩).elim
      · rfl
      · rfl)

/-- **The canonical trace** of a compact closed category (Joyal, Street and Verity): for
`f : R ⊗ Q → S ⊗ Q`,
`R ≅ R ⊗ I → R ⊗ (Q ⊗ Q*) ≅ (R ⊗ Q) ⊗ Q* → (S ⊗ Q) ⊗ Q* ≅ S ⊗ (Q ⊗ Q*) → S ⊗ (Q* ⊗ Q) → S ⊗ I ≅ S`,
with the unit `η` and the counit `ε` of Mathlib's right dual `Q*` and the symmetry on the side of
`ε`. The proof of Paper III's Proposition 2.11 (LOG-011) writes it with Paper III's `cup_Q` and
`cap_Q`, the symmetry on the side of `cup_Q`; both are wires, and that form is not treated
here. -/
noncomputable def trace (f : R ⊗ Q ⟶ S ⊗ Q) : R ⟶ S :=
  (ρ_ R).inv ≫ R ◁ η_ Q Qᘁ ≫ (α_ R Q Qᘁ).inv ≫ f ▷ Qᘁ ≫ (α_ S Q Qᘁ).hom ≫
    S ◁ ((β_ Q Qᘁ).hom ≫ ε_ Q Qᘁ) ≫ (ρ_ S).hom

theorem trace_eq (f : R ⊗ Q ⟶ S ⊗ Q) :
    trace f = (traceIn R Q ≫ f ▷ Qᘁ) ≫ traceOut S Q := by
  simp only [trace, traceIn, traceOut, Category.assoc]

/-- The symbols of `f : R ⊗ Q → S ⊗ Q` placed in `(R ⊕ S) ⊕ (Q ⊕ Q)`: `R` and `S` to the left,
the input `Q` to the first copy of `Q`, the output `Q` to the second. -/
def tracePlace (R S Q : Prog Series) :
    (R ⊗ Q).ports ⊕ (S ⊗ Q).ports ↪ (R.ports ⊕ S.ports) ⊕ (Q.ports ⊕ Q.ports) where
  toFun
    | Sum.inl (Sum.inl r) => Sum.inl (Sum.inl r)
    | Sum.inl (Sum.inr q) => Sum.inr (Sum.inl q)
    | Sum.inr (Sum.inl s) => Sum.inl (Sum.inr s)
    | Sum.inr (Sum.inr q) => Sum.inr (Sum.inr q)
  inj' := by
    rintro ((r | q) | (s | q)) ((r' | q') | (s' | q')) h <;> cases h <;> rfl

/-- **The canonical trace is execution with feedback wires** (Paper III at main bf83d994,
Proposition 2.11 (LOG-011), proof of (1), for every family of series that satisfies the rules of
execution): placed in `(R ⊕ S) ⊕ (Q ⊕ Q)`, the trace of `f : R ⊗ Q → S ⊗ Q` is the execution, on
both copies of `Q`, of `f` beside one wire of the sign of `q` from each output `q` to the input
`q`. The wires of `η`, of the identity of `Q*` and of `ε` compose to these wires (wires compose to
wires), and the wires of `R` and of `S` relabel (the identity law). -/
theorem relabel_inl_trace (f : R ⊗ Q ⟶ S ⊗ Q) :
    relabel (Embedding.inl : R.ports ⊕ S.ports ↪ (R.ports ⊕ S.ports) ⊕ (Q.ports ⊕ Q.ports))
        (trace f).series =
      execute ((Set.range fun q => Sum.inr (Sum.inr q)) ∪ Set.range fun q => Sum.inr (Sum.inl q))
        (relabel (tracePlace R S Q) f.series +
          ∑ q, signedWire wire (Q.sign q) (Sum.inr (Sum.inr q)) (Sum.inr (Sum.inl q))) := by
  let j : (R.ports ⊕ S.ports) ⊕ (Q.ports ⊕ Q.ports) ↪
      (R.ports ⊕ S.ports) ⊕ ((S ⊗ Q) ⊗ Qᘁ).ports :=
    ⟨fun z => match z with
      | Sum.inl z => Sum.inl z
      | Sum.inr (Sum.inl q) => Sum.inr (Sum.inr q)
      | Sum.inr (Sum.inr q) => Sum.inr (Sum.inl (Sum.inr q)),
     by rintro (z | q | q) (z' | q' | q') h <;> cases h <;> rfl⟩
  let c : Q.ports ↪ (R.ports ⊕ S.ports) ⊕ ((S ⊗ Q) ⊗ Qᘁ).ports :=
    ⟨fun q => Sum.inr (Sum.inl (Sum.inr q)), fun _ _ h => by cases h; rfl⟩
  let d : Q.ports ↪ (R.ports ⊕ S.ports) ⊕ ((S ⊗ Q) ⊗ Qᘁ).ports :=
    ⟨fun q => Sum.inr (Sum.inr q), fun _ _ h => by cases h; rfl⟩
  let y : S.ports ↪ (R.ports ⊕ S.ports) ⊕ ((S ⊗ Q) ⊗ Qᘁ).ports :=
    ⟨fun s => Sum.inl (Sum.inr s), fun _ _ h => by cases h; rfl⟩
  let jS : S.ports ↪ (R ⊗ Q).ports ⊕ (S ⊗ Q).ports :=
    ⟨fun s => Sum.inr (Sum.inl s), fun _ _ h => by cases h; rfl⟩
  let k := (bendEmbedding R S Q).trans (leftIn R ((S ⊗ Q) ⊗ Qᘁ) S)
  let e : (R ⊗ Q).ports ⊕ (S ⊗ Q).ports ↪ (R.ports ⊕ S.ports) ⊕ ((S ⊗ Q) ⊗ Qᘁ).ports :=
    (tracePlace R S Q).trans j
  apply relabel_injective j
  rw [relabel_relabel, relabel_congr (e := Embedding.inl.trans j) (e' := Embedding.inl)
    (fun _ => rfl), relabel_execute, map_add, map_sum, relabel_relabel, trace_eq, comp_def,
    relabel_inl_comp, compSeries, traceIn_comp_whiskerRight_series, traceOut_series]
  simp only [map_add, map_sum, relabel_signedWire, relabel_relabel]
  have hrange : (Set.range Sum.inr : Set ((R.ports ⊕ S.ports) ⊕ ((S ⊗ Q) ⊗ Qᘁ).ports)) =
      (Set.range fun t => k (jS t)) ∪ (Set.range c ∪ Set.range d) := by
    ext z
    constructor
    · rintro ⟨(s | q) | q, rfl⟩
      · exact .inl ⟨s, rfl⟩
      · exact .inr (.inl ⟨q, rfl⟩)
      · exact .inr (.inr ⟨q, rfl⟩)
    · rintro (⟨s, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩) <;> exact ⟨_, rfl⟩
  rw [hrange]
  refine (execute_out f.series S.sign Q.sign jS (fun t s' h => f.liesOn _ _ h) k y c d
    (by rintro ((r | q) | (s | q)) t h <;> cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) e (fun _ => rfl) ?_).trans ?_
  · rintro ((r | q) | (s | q)) h
    · rfl
    · rfl
    · exact (h ⟨s, rfl⟩).elim
    · rfl
  · congr 1
    rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
    rfl

end Prog

end Contraction.Logic

namespace Contraction.AtOne

open TranscendentalSyntax
open Function (Embedding)
open CategoryTheory MonoidalCategory Contraction.Logic
open scoped ENNReal

universe u

namespace SortedSeries

variable {Γ α : Type u}

/-! ## The identity law along any map -/

section Merge

variable {T : Type u} (s : T → Sign) (a : T ↪ α)

open Classical in
/-- The signs of the wires of the merging identity law: `s t` at the symbol `a t`. -/
noncomputable def mergeSign : α ⊕ Γ → Sign
  | .inl x => if h : x ∈ Set.range a then s ((Equiv.ofInjective a a.injective).symm ⟨x, h⟩)
      else .pos
  | .inr _ => .pos

theorem mergeSign_apply (t : T) : mergeSign (Γ := Γ) s a (.inl (a t)) = s t := by
  simp only [mergeSign]
  rw [dite_eq_left ⟨t, rfl⟩, Equiv.ofInjective_symm_apply]

/-- The wire of the sign `s t` from `a t` to `m t` is the package's wire of the head `a t`, for
the signs `mergeSign` and the map `ρ` of heads, up to the order of its two literals. -/
theorem signedWire_val_merge (m : T → α) (ρ : α → α) (hρa : ∀ t, ρ (a t) = m t) (t : T) :
    (Contraction.Logic.signedWire (wire (Γ := Γ)) (s t) (a t) (m t)).1 =
      Series.single (Configuration.mk
        (AtOne.wire (mergeSign s a) (Sum.map ρ id) (Sum.inl (a t)))) 1 := by
  rw [show AtOne.wire (mergeSign s a) (Sum.map ρ id) (Sum.inl (a t)) =
      [.literal ⟨(s t).flip, Sum.inl (a t), .var 0⟩, .literal ⟨s t, Sum.inl (m t), .var 0⟩] by
    simp only [AtOne.wire, mergeSign_apply, Sum.map_inl, hρa]]
  cases s t with
  | pos => rfl
  | neg =>
    show Series.single (wireConfiguration _ _) 1 = _
    rw [wireConfiguration, mk_eq_mk_of_perm (List.Perm.swap _ _ [])]
    rfl

/-- The wires of the merging identity law are the package's wires of the heads `a t`. -/
theorem sum_signedWire_val_merge [Fintype T] (m : T → α) (ρ : α → α)
    (hρa : ∀ t, ρ (a t) = m t) :
    (∑ t, Contraction.Logic.signedWire (wire (Γ := Γ)) (s t) (a t) (m t)).1 =
      Series.wires (Sum.inl '' Set.range a) (mergeSign s a) (Sum.map ρ id) := by
  funext E
  rw [AddSubmonoid.coe_finsetSum, Finset.sum_apply]
  refine (Finset.sum_congr rfl fun t _ =>
    congrFun (signedWire_val_merge s a m ρ hρa t) E).trans ?_
  rw [Series.sum_single_apply]
  let e : T ≃ (Sum.inl '' Set.range a : Set (α ⊕ Γ)) :=
    Equiv.ofBijective (fun t => ⟨Sum.inl (a t), ⟨_, ⟨t, rfl⟩, rfl⟩⟩)
      ⟨fun t t' h => a.injective (Sum.inl_injective (congrArg Subtype.val h)), by
        rintro ⟨_, _, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, rfl⟩⟩
  show _ = ∑' x : {x : (Sum.inl '' Set.range a : Set (α ⊕ Γ)) //
    Configuration.mk (AtOne.wire (mergeSign s a) (Sum.map ρ id) x.1) = E}, (1 : ℝ≥0∞)
  exact (Equiv.subtypeEquiv (p := fun t : T =>
      Configuration.mk (AtOne.wire (mergeSign s a) (Sum.map ρ id) (Sum.inl (a t))) = E)
    (q := fun x : (Sum.inl '' Set.range a : Set (α ⊕ Γ)) =>
      Configuration.mk (AtOne.wire (mergeSign s a) (Sum.map ρ id) x.1) = E)
    e fun _ => Iff.rfl).tsum_eq fun _ => (1 : ℝ≥0∞)

/-- **The identity law along any map** (Paper III at main bf83d994, Proposition 2.11 (LOG-011),
proof of (1): "Executing `Q'` first replaces each literal of `f` on `a'` by one on `a`"). Let the
literals of `σ` on the symbols `a t` have the signs `s t`, and let the wires of these signs carry
each `a t` to a symbol `m t` outside the `a t`, any map `m`. Executing the symbols `a t` relabels
`σ` along any `ρ` that sends `a t` to `m t` and fixes the other symbols, with the same weights:
`σ` may have literals on the symbols `m t` too, and `ρ` may merge. The class `ExecutionRules`
states the identity law along injections only; this is the package's
`Series.execution_add_wires`, which allows a map. -/
theorem execute_add_wires_merge [Fintype T] (σ : SortedSeries Γ α) (m : T → α)
    (hm : ∀ t t', m t ≠ a t') (hs : ∀ t s', HasLiteral σ (a t) s' → s' = s t) (ρ : α → α)
    (hρa : ∀ t, ρ (a t) = m t) (hρ : ∀ x, x ∉ Set.range a → ρ x = x) :
    execute (Set.range a) (σ + ∑ t, Contraction.Logic.signedWire wire (s t) (a t) (m t)) =
      mapHeads ρ σ := by
  classical
  have hS : ∀ E, σ.1 E ≠ 0 → ∀ p ∈ E.heads, p.2 ∈ (Sum.inl '' Set.range a : Set (α ⊕ Γ)) →
      p.1 = mergeSign s a p.2 := by
    rintro E hE ⟨s', _⟩ hp ⟨_, ⟨t, rfl⟩, rfl⟩
    rw [mergeSign_apply]
    exact hs t s' ⟨E, hE, hp⟩
  have hfix : ∀ E, σ.1 E ≠ 0 → ∀ p ∈ E.heads, p.2 ∉ (Sum.inl '' Set.range a : Set (α ⊕ Γ)) →
      Sum.map ρ id p.2 = p.2 := by
    rintro E hE ⟨s', x | g⟩ hp hx
    · rw [Sum.map_inl, hρ x fun h => hx ⟨x, h, rfl⟩]
    · rfl
  have hρ' : ∀ x ∈ (Sum.inl '' Set.range a : Set (α ⊕ Γ)),
      Sum.map ρ id x ∉ (Sum.inl '' Set.range a : Set (α ⊕ Γ)) := by
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨_, ⟨t', rfl⟩, h⟩
    rw [Sum.map_inl, hρa, Sum.inl.injEq] at h
    exact hm t t' h.symm
  apply Subtype.ext
  rw [execute_val, AddSubmonoid.coe_add, sum_signedWire_val_merge s a m ρ hρa, mapHeads_val]
  refine (Series.execution_add_wires (S := Sum.inl '' Set.range a) (sgn := mergeSign s a)
    (ρ := Sum.map ρ id) σ.1 hS hfix hρ').trans ?_
  show Series.pushforward (Configuration.relabel (Sum.map ρ id)) σ.1 = _
  refine Series.pushforward_congr fun E hE => ?_
  rw [Configuration.relabel_eq_mapSymbols]
  exact Configuration.mapSymbols_congr (σ.sorted hE) (fun _ => rfl) fun _ => rfl

end Merge

/-- Executing `R` and then `S` is executing `R ∪ S`. -/
theorem execute_execute (R S : Set α) (σ : SortedSeries Γ α) :
    execute S (execute R σ) = execute (R ∪ S) σ := by
  simpa using execute_add_execute R S σ 0 fun _ _ _ => not_hasLiteral_zero _ _

end SortedSeries

namespace CalculusProg

variable {Γ : Type u} {R S Q : CalculusProg Γ}

/-- The output `Q` of `f : R ⊗ Q → S ⊗ Q` merged into its input `Q`: Paper III's map `ρ` of
Proposition 2.11(1), on the symbols of `f`, which are placed in `(R ⊕ S) ⊕ Q`. -/
def traceMerge (R S Q : CalculusProg Γ) :
    (R ⊗ Q).ports ⊕ (S ⊗ Q).ports → (R.ports ⊕ S.ports) ⊕ Q.ports
  | Sum.inl (Sum.inl r) => Sum.inl (Sum.inl r)
  | Sum.inl (Sum.inr q) => Sum.inr q
  | Sum.inr (Sum.inl s) => Sum.inl (Sum.inr s)
  | Sum.inr (Sum.inr q) => Sum.inr q

/-- **Execution is a trace** (Paper III at main bf83d994, Proposition 2.11 (LOG-011), (1), the
formula of the trace): in the category of the series at 1, the canonical trace of
`f : R ⊗ Q → S ⊗ Q` is `(ρf)_Q`, where `ρ` merges the output `Q` of `f` into its input `Q`
(`traceMerge`). Placed in `(R ⊕ S) ⊕ Q`, the trace is the execution on `Q` of `f` relabelled
along `ρ`. It holds for every interface `Q`, of any signs. -/
theorem mapHeads_inl_trace (f : R ⊗ Q ⟶ S ⊗ Q) :
    SortedSeries.mapHeads Sum.inl (Prog.trace f).series =
      SortedSeries.execute (Set.range Sum.inr)
        (SortedSeries.mapHeads (traceMerge R S Q) f.series) := by
  let j : (R.ports ⊕ S.ports) ⊕ Q.ports → (R.ports ⊕ S.ports) ⊕ (Q.ports ⊕ Q.ports) :=
    Sum.map id Sum.inl
  have hj : Function.Injective j := Function.injective_id.sumMap Sum.inl_injective
  let μ : (R.ports ⊕ S.ports) ⊕ (Q.ports ⊕ Q.ports) → (R.ports ⊕ S.ports) ⊕ (Q.ports ⊕ Q.ports)
    | Sum.inr (Sum.inr q) => Sum.inr (Sum.inl q)
    | z => z
  have htr : SortedSeries.mapHeads
      (Sum.inl : R.ports ⊕ S.ports → (R.ports ⊕ S.ports) ⊕ (Q.ports ⊕ Q.ports))
        (Prog.trace f).series =
      SortedSeries.execute
        ((Set.range fun q => Sum.inr (Sum.inr q)) ∪ Set.range fun q => Sum.inr (Sum.inl q))
        (SortedSeries.mapHeads (Prog.tracePlace R S Q) f.series +
          ∑ q, signedWire SortedSeries.wire (Q.sign q) (Sum.inr (Sum.inr q))
            (Sum.inr (Sum.inl q))) :=
    Prog.relabel_inl_trace f
  have hm : SortedSeries.execute (Set.range fun q => Sum.inr (Sum.inr q))
      (SortedSeries.mapHeads (Prog.tracePlace R S Q) f.series +
        ∑ q, signedWire SortedSeries.wire (Q.sign q) (Sum.inr (Sum.inr q))
          (Sum.inr (Sum.inl q))) =
      SortedSeries.mapHeads μ (SortedSeries.mapHeads (Prog.tracePlace R S Q) f.series) :=
    SortedSeries.execute_add_wires_merge Q.sign
    ⟨fun q => (Sum.inr (Sum.inr q) : (R.ports ⊕ S.ports) ⊕ (Q.ports ⊕ Q.ports)),
      fun _ _ h => by cases h; rfl⟩
    (SortedSeries.mapHeads (Prog.tracePlace R S Q) f.series) (fun q => Sum.inr (Sum.inl q))
    (fun _ _ h => by cases h)
    (fun t s' h => by
      obtain ⟨y, hy, h⟩ :=
        (SortedSeries.hasLiteral_mapHeads (Prog.tracePlace R S Q).injective).1 h
      rcases y with (r | q) | (s | q) <;> cases hy
      exact f.liesOn _ _ h)
    μ (fun _ => rfl) (by
      rintro (z | q | q) h
      · rfl
      · rfl
      · exact (h ⟨q, rfl⟩).elim)
  have hμ : μ ∘ Prog.tracePlace R S Q = j ∘ traceMerge R S Q := by
    funext z
    rcases z with (r | q) | (s | q) <;> rfl
  apply SortedSeries.mapHeads_injective hj
  rw [← SortedSeries.mapHeads_comp, show j ∘ (Sum.inl : R.ports ⊕ S.ports → _) = Sum.inl from rfl,
    htr, ← SortedSeries.execute_execute, hm, ← SortedSeries.mapHeads_comp, hμ,
    SortedSeries.mapHeads_comp, SortedSeries.mapHeads_execute hj, ← Set.range_comp]
  rfl

end CalculusProg

end Contraction.AtOne
