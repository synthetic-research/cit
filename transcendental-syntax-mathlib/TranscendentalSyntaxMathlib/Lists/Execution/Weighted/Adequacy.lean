import Mathlib.Algebra.BigOperators.Field
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Frames
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Weights
import TranscendentalSyntax.Staging.Labelled.Fibres

/-!
# Weighted hiding adequacy

The first paper at f4bcd4dd, Theorem 6.27 (weighted hiding adequacy), items 1 (fibres) and 2
(executions), with the weighted objects of its Definition 6.26
(`TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Weights`). Fix an enriched object `X`, sets of symbols `A ⊆ B`
(`hAB`) and an enriched object `W`. As in the core's form of the paper's Theorem 6.11
(`TranscendentalSyntax.Staging.Labelled.Adequacy` and `.Fibres`), the context comes first:
`S` is the execution of `W ⊎ Hide_A(X)` on `B` (`W.union (X.hide A)`, the paper's `X ∖ A + W`),
`U` that of `W ⊎ X` on `B`, and `q : S → U` is the core's
`TranscendentalSyntax.EnrichedObject.expansionClass`, the class of the expansion of a
representative. The weights are `wX` on `X`, `wW` on `W`, side by side on `W ⊎ X`, and on the
hiding the weights `μ(δ_κ)` (`hiddenWeight`).

* **Contractions along frames** (`frameClass`). Fix a class `c₀ ∈ S` over `d ∈ U`: the
  contraction along a frame `π⁰`, in the paragraph after the paper's proof. A frame of the
  representative of `c₀` (`Frame`, in `TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Frames`) is an automorphism
  of the representative `δ_κ` at each instance of a class `κ` of `X` on `A`; the class of its
  reattachment (the core's `Staging.reattach`, accepted by
  `TranscendentalSyntax.EnrichedObject.accepted_reattach_hide`) lies over `d`
  (`TranscendentalSyntax.EnrichedObject.expansionClass_reattach`), and is the paper's
  contraction along that frame.
* **The fibre consists of the contractions along frames** (`frameClass_surjective`): every
  class over `d` is the class of a reattachment of `c₀`
  (`TranscendentalSyntax.EnrichedObject.expansionClass_eq_iff`, Theorem 6.11(2) in the core), and
  every reattachment is one along a frame. So the fibre is finite (`finite_fibre`).
* **Orbits, stabilisers and counting** (`card_frameClass_mul`): the frames whose contraction is
  in a class `c` of the fibre, times `|Aut(δ_c)|`, are `|Aut(Γ)|`, with `Γ` the representative
  of `d`. This is the package's count of frames (`card_isomorphic_mul_autCard`), with the
  expansion of the representative of `c₀` isomorphic to `Γ`
  (`TranscendentalSyntax.EnrichedObject.accepted_expand`). Summed over the fibre, these frames
  are all frames (`sum_card_frameClass`): `∏_j |Aut(δ_{κ_j})|` of them (`hiddenAutProduct`).
* **Item 1, the first identity** (`finsum_inv_autCard_fibre` in `ℚ≥0`, `tsum_inv_autCard_fibre`
  in `[0, ∞]`): `∑_{[Δ] ∈ q⁻¹[Γ]} 1/|Aut(Δ)| = ∏_j |Aut(δ_{κ_j})| / |Aut(Γ)|`.
* **Item 1, the second identity** (`tsum_groupoidWeight_fibre`):
  `∑_{[Δ] ∈ q⁻¹[Γ]} μ(Δ) = μ(Γ)`. The classes of the fibre have the same instances up to
  isomorphism (`prod_map_instances_fibre`), so the same weight `w(Γ) / ∏_j |Aut(δ_{κ_j})|`
  (`interactionWeight_staged`).
* **Item 2** (`weightedExecution_union_hide`): when `W` is free of `A`,
  `⟨X ∖ A + W⟩^μ_B = ⟨X + W⟩^μ_B` at every labelled clause. The sum over `S` is regrouped by the
  fibres of `q` (in `[0, ∞]`, `ENNReal.tsum_sigma'`); every fibre is nonempty, and lies over the
  residual of its class up to variants
  (`TranscendentalSyntax.EnrichedObject.residual_expansionClass`, Theorem 6.11(1) in the core).

The classes `κ_1, …, κ_m` of the paper, those of the `A`-components of `Γ` made of instances of
clauses of `X`, are read here on the class `c₀` of the fibre: they are the indices of the
instances of its representative that are classes of `X` on `A` (the paper's proof: `u ↦ j(u)`
is a bijection). Their product `∏_j |Aut(δ_{κ_j})|` is `hiddenAutProduct c₀`, the same at every
class of the fibre (`hiddenAutProduct_eq`). Item 1 is stated for a class `d ∈ U` with a class
`c₀` over it: when `W` is free of `A` (`W.Avoids A`), every class of `U` has one
(`TranscendentalSyntax.EnrichedObject.expansionClass_surjective`, Theorem 6.11(1) in the core).
Neither rigidity nor finiteness is assumed. Automorphisms are counted on the instances (the
package's `InstanceIso.autCard`).
-/

namespace Contraction

open TranscendentalSyntax Staging
open scoped ENNReal NNRat

universe u v

section StagedWeights

variable {ι ι' K : Type u} {Symbol : Type v} {Ψ : ι → Clause Symbol}

/-- **The weight of a staged interaction**: with the groupoid weights `μ(rep k)` on the pieces,
the weight of `ε` is the weight of its expansion divided by the product of the numbers of
automorphisms of the pieces at its instances. -/
theorem interactionWeight_staged (rep : K → TranscendentalSyntax.Interaction ι)
    (wW : ι' → ℝ≥0∞) (wX : ι → ℝ≥0∞) (ε : TranscendentalSyntax.Interaction (ι' ⊕ K)) :
    interactionWeight (Sum.elim wW fun k => groupoidWeight wX (rep k)) ε =
      interactionWeight (Sum.elim wW wX) (expand Ψ rep ε) *
        ((pieceAutProduct rep ε : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold interactionWeight pieceAutProduct
  rw [expand_instances]
  generalize ε.instances = L
  induction L with
  | nil => simp
  | cons s L ih =>
      rw [List.map_cons, List.prod_cons, ih, List.flatMap_cons, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons, Nat.cast_mul,
        ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
      have hs : Sum.elim wW (fun k => groupoidWeight wX (rep k)) s =
          ((block rep s).map (Sum.elim wW wX)).prod *
            ((Sum.elim (fun _ => 1) (fun k => InstanceIso.autCard (rep k)) s : ℕ) :
              ℝ≥0∞)⁻¹ := by
        cases s with
        | inl j => simp [block]
        | inr k =>
            simp [block, groupoidWeight, interactionWeight, div_eq_mul_inv, List.map_map,
              Function.comp_def]
      rw [hs]
      ring

end StagedWeights

section Adequacy

variable {Symbol : Type v} [DecidableEq Symbol] {ι κ : Type u} {X : EnrichedObject ι Symbol}
  {A B : Symbol → Prop} {W : EnrichedObject κ Symbol}

/-- The product, over the instances of the representative of a class of `S` that are classes `κ`
of `X` on `A`, of `|Aut(δ_κ)|`: the paper's `∏_j |Aut(δ_{κ_j})|`, the number of frames. -/
noncomputable def hiddenAutProduct (c : EnrichedExecution (W.union (X.hide A)) B) : ℕ :=
  pieceAutProduct (EnrichedExecution.rep X A) (EnrichedExecution.rep (W.union (X.hide A)) B c)

/-- **The contraction along a frame**: the class of the reattachment of the representative of
`c₀` along a frame, which lies over the image of `c₀`. -/
noncomputable def frameClass (hAB : ∀ s, A s → B s)
    (c₀ : EnrichedExecution (W.union (X.hide A)) B)
    (t : Frame (EnrichedExecution.rep X A) (EnrichedExecution.rep (W.union (X.hide A)) B c₀)) :
    {c : EnrichedExecution (W.union (X.hide A)) B //
      EnrichedObject.expansionClass X A W B hAB c =
        EnrichedObject.expansionClass X A W B hAB c₀} :=
  ⟨EnrichedExecution.mk _ B (reattach X.values (EnrichedExecution.rep X A)
      (EnrichedExecution.rep _ B c₀)
      (t.isos (linksAtInstances_pieces EnrichedObject.exposedPieces_rep)))
      (EnrichedObject.accepted_reattach_hide (EnrichedExecution.rep_accepted _ B c₀) _),
    by rw [EnrichedObject.expansionClass_reattach hAB (EnrichedExecution.rep_accepted _ B c₀),
      EnrichedExecution.mk_rep]⟩

/-- **The fibre consists of the contractions along frames.** -/
theorem frameClass_surjective (hAB : ∀ s, A s → B s)
    (c₀ : EnrichedExecution (W.union (X.hide A)) B) :
    Function.Surjective (frameClass hAB c₀) := by
  rintro ⟨c, hc⟩
  have hε := EnrichedExecution.rep_accepted (W.union (X.hide A)) B c₀
  rw [← EnrichedExecution.mk_rep _ B c₀] at hc
  obtain ⟨α, rfl⟩ := (EnrichedObject.expansionClass_eq_iff hAB hε _).1 hc
  refine ⟨Frame.ofIsos _ α, Subtype.ext ?_⟩
  refine (EnrichedExecution.mk_eq_mk _ B).2 ?_
  rw [reattach_isos_ofIsos]
  exact TranscendentalSyntax.Interaction.Isomorphic.refl _

/-- Two frames give the same class exactly when their contractions are isomorphic. -/
theorem frameClass_eq_iff (hAB : ∀ s, A s → B s)
    (c₀ : EnrichedExecution (W.union (X.hide A)) B)
    (t t' : Frame (EnrichedExecution.rep X A) (EnrichedExecution.rep (W.union (X.hide A)) B c₀)) :
    frameClass hAB c₀ t' = frameClass hAB c₀ t ↔
      TranscendentalSyntax.Interaction.Isomorphic
        (reattach X.values (EnrichedExecution.rep X A) (EnrichedExecution.rep _ B c₀)
          (t'.isos (linksAtInstances_pieces EnrichedObject.exposedPieces_rep)))
        (reattach X.values (EnrichedExecution.rep X A) (EnrichedExecution.rep _ B c₀)
          (t.isos (linksAtInstances_pieces EnrichedObject.exposedPieces_rep))) := by
  rw [Subtype.ext_iff]
  exact EnrichedExecution.mk_eq_mk _ B

/-- **Orbits, stabilisers and counting**: the frames whose contraction is in a class `c` of the
fibre over the image of `c₀`, times `|Aut(δ_c)|`, are as many as the automorphisms of the
representative of the image. -/
theorem card_frameClass_mul (hAB : ∀ s, A s → B s)
    (c₀ : EnrichedExecution (W.union (X.hide A)) B)
    (c : {c : EnrichedExecution (W.union (X.hide A)) B //
      EnrichedObject.expansionClass X A W B hAB c =
        EnrichedObject.expansionClass X A W B hAB c₀}) :
    Nat.card {t // frameClass hAB c₀ t = c} *
        InstanceIso.autCard (EnrichedExecution.rep (W.union (X.hide A)) B c.1) =
      InstanceIso.autCard (EnrichedExecution.rep (W.union X) B
        (EnrichedObject.expansionClass X A W B hAB c₀)) := by
  obtain ⟨t, rfl⟩ := frameClass_surjective hAB c₀ c
  have hε := EnrichedExecution.rep_accepted (W.union (X.hide A)) B c₀
  have hRt := EnrichedObject.accepted_reattach_hide hε
    (t.isos (linksAtInstances_pieces EnrichedObject.exposedPieces_rep))
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun t' => frameClass_eq_iff hAB c₀ t t')]
  have h1 : InstanceIso.autCard (EnrichedExecution.rep (W.union (X.hide A)) B
      (frameClass hAB c₀ t).1) =
        InstanceIso.autCard (reattach X.values (EnrichedExecution.rep X A)
          (EnrichedExecution.rep _ B c₀)
            (t.isos (linksAtInstances_pieces EnrichedObject.exposedPieces_rep))) :=
    InstanceIso.autCard_eq_of_isomorphic (linksAtInstances_of_admissible hRt.admissible)
      (linksAtInstances_of_admissible (EnrichedExecution.rep_accepted _ B _).admissible)
      (EnrichedExecution.isomorphic_rep _ B _ hRt)
  have h2 : InstanceIso.autCard (EnrichedExecution.rep (W.union X) B
      (EnrichedObject.expansionClass X A W B hAB c₀)) =
        InstanceIso.autCard (expand X.values (EnrichedExecution.rep X A)
          (EnrichedExecution.rep _ B c₀)) := by
    conv_lhs => rw [← EnrichedExecution.mk_rep _ B c₀, EnrichedObject.expansionClass_mk]
    exact InstanceIso.autCard_eq_of_isomorphic
      (linksAtInstances_of_admissible (EnrichedObject.accepted_expand hAB hε).admissible)
      (linksAtInstances_of_admissible (EnrichedExecution.rep_accepted _ B _).admissible)
      (EnrichedExecution.isomorphic_rep _ B _ _)
  rw [h1, h2]
  exact card_isomorphic_mul_autCard EnrichedObject.exposedPieces_rep
    (fun c => (EnrichedExecution.rep_accepted X A c).solvable) hAB
    EnrichedObject.eq_of_isomorphic_rep (EnrichedObject.admissible_staged hε) t

/-- The fibre of `q` over the image of a class is finite. -/
theorem finite_fibre (hAB : ∀ s, A s → B s) (c₀ : EnrichedExecution (W.union (X.hide A)) B) :
    Finite {c : EnrichedExecution (W.union (X.hide A)) B //
      EnrichedObject.expansionClass X A W B hAB c =
        EnrichedObject.expansionClass X A W B hAB c₀} :=
  Finite.of_surjective _ (frameClass_surjective hAB c₀)

/-- Summed over the fibre, the frames of the classes are all frames, `∏_j |Aut(δ_{κ_j})|` of
them. -/
theorem sum_card_frameClass (hAB : ∀ s, A s → B s)
    (c₀ : EnrichedExecution (W.union (X.hide A)) B)
    [Fintype {c : EnrichedExecution (W.union (X.hide A)) B //
      EnrichedObject.expansionClass X A W B hAB c =
        EnrichedObject.expansionClass X A W B hAB c₀}] :
    ∑ c, Nat.card {t // frameClass hAB c₀ t = c} = hiddenAutProduct c₀ := by
  rw [hiddenAutProduct, ← card_frame,
    ← Nat.card_congr (Equiv.sigmaFiberEquiv (frameClass hAB c₀)), Nat.card_sigma]

/-- The classes of a fibre have the same instances up to isomorphism: products over their
instances agree. -/
theorem prod_map_instances_fibre (hAB : ∀ s, A s → B s)
    (c₀ : EnrichedExecution (W.union (X.hide A)) B)
    (c : {c : EnrichedExecution (W.union (X.hide A)) B //
      EnrichedObject.expansionClass X A W B hAB c =
        EnrichedObject.expansionClass X A W B hAB c₀})
    {M : Type*} [CommMonoid M] (g : κ ⊕ EnrichedExecution X A → M) :
    ((EnrichedExecution.rep (W.union (X.hide A)) B c.1).instances.map g).prod =
      ((EnrichedExecution.rep (W.union (X.hide A)) B c₀).instances.map g).prod := by
  obtain ⟨t, rfl⟩ := frameClass_surjective hAB c₀ c
  have hε := EnrichedExecution.rep_accepted (W.union (X.hide A)) B c₀
  have hRt := EnrichedObject.accepted_reattach_hide hε
    (t.isos (linksAtInstances_pieces EnrichedObject.exposedPieces_rep))
  obtain ⟨f⟩ := (isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_of_admissible hRt.admissible)
    (linksAtInstances_of_admissible (EnrichedExecution.rep_accepted _ B _).admissible)).1
      (EnrichedExecution.isomorphic_rep _ B _ hRt)
  exact f.prod_map_instances g

/-- The product `∏_j |Aut(δ_{κ_j})|` is the same at every class of a fibre. -/
theorem hiddenAutProduct_eq (hAB : ∀ s, A s → B s)
    {c c' : EnrichedExecution (W.union (X.hide A)) B}
    (h : EnrichedObject.expansionClass X A W B hAB c =
      EnrichedObject.expansionClass X A W B hAB c') :
    hiddenAutProduct c = hiddenAutProduct c' :=
  prod_map_instances_fibre hAB c' ⟨c, h⟩ _

/-- **Theorem 6.27(1), the first identity, in `ℚ≥0`**: over the fibre of a class `d` of `U` with
a class `c₀` over it, `∑_{[Δ] ∈ q⁻¹[Γ]} 1/|Aut(Δ)| = ∏_j |Aut(δ_{κ_j})| / |Aut(Γ)|`. The fibre is
finite, so the sum is a finite one. -/
theorem finsum_inv_autCard_fibre (hAB : ∀ s, A s → B s)
    {c₀ : EnrichedExecution (W.union (X.hide A)) B} {d : EnrichedExecution (W.union X) B}
    (hd : EnrichedObject.expansionClass X A W B hAB c₀ = d) :
    ∑ᶠ c : {c : EnrichedExecution (W.union (X.hide A)) B //
        EnrichedObject.expansionClass X A W B hAB c = d},
      ((InstanceIso.autCard (EnrichedExecution.rep (W.union (X.hide A)) B c.1) : ℚ≥0))⁻¹ =
        (hiddenAutProduct c₀ : ℚ≥0) /
          InstanceIso.autCard (EnrichedExecution.rep (W.union X) B d) := by
  subst hd
  have := finite_fibre hAB c₀
  have := Fintype.ofFinite {c : EnrichedExecution (W.union (X.hide A)) B //
    EnrichedObject.expansionClass X A W B hAB c = EnrichedObject.expansionClass X A W B hAB c₀}
  rw [finsum_eq_sum_of_fintype]
  have key : ∀ c : {c : EnrichedExecution (W.union (X.hide A)) B //
      EnrichedObject.expansionClass X A W B hAB c =
        EnrichedObject.expansionClass X A W B hAB c₀},
      ((InstanceIso.autCard (EnrichedExecution.rep (W.union (X.hide A)) B c.1) : ℚ≥0))⁻¹ =
        (Nat.card {t // frameClass hAB c₀ t = c} : ℚ≥0) /
          InstanceIso.autCard (EnrichedExecution.rep (W.union X) B
            (EnrichedObject.expansionClass X A W B hAB c₀)) := by
    intro c
    obtain ⟨t, ht⟩ := frameClass_surjective hAB c₀ c
    have hn : (Nat.card {t // frameClass hAB c₀ t = c} : ℚ≥0) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.card_ne_zero.2 ⟨⟨⟨t, ht⟩⟩, inferInstance⟩)
    rw [← card_frameClass_mul hAB c₀ c, Nat.cast_mul, div_mul_cancel_left₀ hn]
  rw [Finset.sum_congr rfl fun c _ => key c, ← Finset.sum_div, ← Nat.cast_sum,
    sum_card_frameClass hAB c₀]

/-- **Theorem 6.27(1), the first identity, in `[0, ∞]`**: over the fibre of a class `d` of `U`
with a class `c₀` over it, `∑_{[Δ] ∈ q⁻¹[Γ]} 1/|Aut(Δ)| = ∏_j |Aut(δ_{κ_j})| / |Aut(Γ)|`. -/
theorem tsum_inv_autCard_fibre (hAB : ∀ s, A s → B s)
    {c₀ : EnrichedExecution (W.union (X.hide A)) B} {d : EnrichedExecution (W.union X) B}
    (hd : EnrichedObject.expansionClass X A W B hAB c₀ = d) :
    ∑' c : {c : EnrichedExecution (W.union (X.hide A)) B //
        EnrichedObject.expansionClass X A W B hAB c = d},
      ((InstanceIso.autCard (EnrichedExecution.rep (W.union (X.hide A)) B c.1) : ℝ≥0∞))⁻¹ =
        (hiddenAutProduct c₀ : ℝ≥0∞) /
          InstanceIso.autCard (EnrichedExecution.rep (W.union X) B d) := by
  subst hd
  have := finite_fibre hAB c₀
  have := Fintype.ofFinite {c : EnrichedExecution (W.union (X.hide A)) B //
    EnrichedObject.expansionClass X A W B hAB c = EnrichedObject.expansionClass X A W B hAB c₀}
  rw [tsum_fintype]
  have key : ∀ c : {c : EnrichedExecution (W.union (X.hide A)) B //
      EnrichedObject.expansionClass X A W B hAB c =
        EnrichedObject.expansionClass X A W B hAB c₀},
      ((InstanceIso.autCard (EnrichedExecution.rep (W.union (X.hide A)) B c.1) : ℝ≥0∞))⁻¹ =
        (Nat.card {t // frameClass hAB c₀ t = c} : ℝ≥0∞) *
          ((InstanceIso.autCard (EnrichedExecution.rep (W.union X) B
            (EnrichedObject.expansionClass X A W B hAB c₀)) : ℝ≥0∞))⁻¹ := by
    intro c
    obtain ⟨t, ht⟩ := frameClass_surjective hAB c₀ c
    have hn : (Nat.card {t // frameClass hAB c₀ t = c} : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.card_ne_zero.2 ⟨⟨⟨t, ht⟩⟩, inferInstance⟩)
    rw [← card_frameClass_mul hAB c₀ c, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl hn) (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
      ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _), one_mul]
  rw [Finset.sum_congr rfl fun c _ => key c, ← Finset.sum_mul, ← Nat.cast_sum,
    sum_card_frameClass hAB c₀, div_eq_mul_inv]

/-- **Theorem 6.27(1), the second identity**: over the fibre of a class `d` of `U` with a class
`c₀` over it, `∑_{[Δ] ∈ q⁻¹[Γ]} μ(Δ) = μ(Γ)`, with the weights `wX` on `X`, `wW` on `W`, and
`μ(δ_κ)` on the clause of `Hide_A(X)` at each class `κ`. -/
theorem tsum_groupoidWeight_fibre (hAB : ∀ s, A s → B s) (wX : ι → ℝ≥0∞) (wW : κ → ℝ≥0∞)
    {c₀ : EnrichedExecution (W.union (X.hide A)) B} {d : EnrichedExecution (W.union X) B}
    (hd : EnrichedObject.expansionClass X A W B hAB c₀ = d) :
    ∑' c : {c : EnrichedExecution (W.union (X.hide A)) B //
        EnrichedObject.expansionClass X A W B hAB c = d},
      groupoidWeight (Sum.elim wW (hiddenWeight X wX A))
        (EnrichedExecution.rep (W.union (X.hide A)) B c.1) =
      groupoidWeight (Sum.elim wW wX) (EnrichedExecution.rep (W.union X) B d) := by
  subst hd
  have hε := EnrichedExecution.rep_accepted (W.union (X.hide A)) B c₀
  have hU : interactionWeight (Sum.elim wW wX) (EnrichedExecution.rep (W.union X) B
      (EnrichedObject.expansionClass X A W B hAB c₀)) =
        interactionWeight (Sum.elim wW wX) (expand X.values (EnrichedExecution.rep X A)
          (EnrichedExecution.rep _ B c₀)) := by
    conv_lhs => rw [← EnrichedExecution.mk_rep _ B c₀, EnrichedObject.expansionClass_mk]
    obtain ⟨f⟩ := (isomorphic_iff_nonempty_instanceIso
      (linksAtInstances_of_admissible (EnrichedObject.accepted_expand hAB hε).admissible)
      (linksAtInstances_of_admissible (EnrichedExecution.rep_accepted _ B _).admissible)).1
        (EnrichedExecution.isomorphic_rep _ B _ (EnrichedObject.accepted_expand hAB hε))
    exact interactionWeight_eq f
  have hP : (hiddenAutProduct c₀ : ℝ≥0∞) ≠ 0 := by
    rw [hiddenAutProduct, ← card_frame, Nat.cast_ne_zero, Nat.card_ne_zero]
    exact ⟨⟨fun _ => InstanceIso.refl _⟩, inferInstance⟩
  calc ∑' c : {c : EnrichedExecution (W.union (X.hide A)) B //
        EnrichedObject.expansionClass X A W B hAB c =
          EnrichedObject.expansionClass X A W B hAB c₀},
        groupoidWeight (Sum.elim wW (hiddenWeight X wX A))
          (EnrichedExecution.rep (W.union (X.hide A)) B c.1)
      = ∑' c : {c : EnrichedExecution (W.union (X.hide A)) B //
          EnrichedObject.expansionClass X A W B hAB c =
            EnrichedObject.expansionClass X A W B hAB c₀},
          interactionWeight (Sum.elim wW (hiddenWeight X wX A))
              (EnrichedExecution.rep _ B c₀) *
            ((InstanceIso.autCard (EnrichedExecution.rep (W.union (X.hide A)) B c.1) :
              ℝ≥0∞))⁻¹ :=
        tsum_congr fun c => by
          rw [groupoidWeight, div_eq_mul_inv, interactionWeight, interactionWeight,
            prod_map_instances_fibre hAB c₀ c]
    _ = interactionWeight (Sum.elim wW (hiddenWeight X wX A)) (EnrichedExecution.rep _ B c₀) *
          ((hiddenAutProduct c₀ : ℝ≥0∞) /
            InstanceIso.autCard (EnrichedExecution.rep (W.union X) B
              (EnrichedObject.expansionClass X A W B hAB c₀))) := by
        rw [ENNReal.tsum_mul_left, tsum_inv_autCard_fibre hAB rfl]
    _ = groupoidWeight (Sum.elim wW wX) (EnrichedExecution.rep (W.union X) B
          (EnrichedObject.expansionClass X A W B hAB c₀)) := by
        rw [groupoidWeight, hU]
        rw [show interactionWeight (Sum.elim wW (hiddenWeight X wX A))
              (EnrichedExecution.rep _ B c₀) =
            interactionWeight (Sum.elim wW wX) (expand X.values (EnrichedExecution.rep X A)
              (EnrichedExecution.rep _ B c₀)) * (hiddenAutProduct c₀ : ℝ≥0∞)⁻¹ from
          interactionWeight_staged (Ψ := X.values) (EnrichedExecution.rep X A) wW wX _]
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
          ← mul_assoc _ (hiddenAutProduct c₀ : ℝ≥0∞),
          ENNReal.inv_mul_cancel hP (ENNReal.natCast_ne_top _), one_mul]

/-- **Theorem 6.27(2), the executions**: when `W` is free of `A`, the weighted executions on `B`
of `W ⊎ Hide_A(X)`, with the weights `μ(δ_κ)` on the hiding, and of `W ⊎ X` agree at every
labelled clause: `⟨X ∖ A + W⟩^μ_B = ⟨X + W⟩^μ_B`. -/
theorem weightedExecution_union_hide (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (wX : ι → ℝ≥0∞) (wW : κ → ℝ≥0∞) (R : LabelledClause Symbol) :
    weightedExecution (W.union (X.hide A)) (Sum.elim wW (hiddenWeight X wX A)) B R =
      weightedExecution (W.union X) (Sum.elim wW wX) B R := by
  rw [weightedExecution_eq_tsum, weightedExecution_eq_tsum,
    ← (Equiv.sigmaFiberEquiv (EnrichedObject.expansionClass X A W B hAB)).tsum_eq,
    ENNReal.tsum_sigma']
  refine tsum_congr fun d => ?_
  simp only [Equiv.sigmaFiberEquiv_apply]
  obtain ⟨c₀, hc₀⟩ := EnrichedObject.expansionClass_surjective hAB hW d
  by_cases hd : LabelledClause.Variant (EnrichedExecution.residual (W.union X) B d) R
  · rw [Set.indicator_of_mem (s := {d | LabelledClause.Variant
      (EnrichedExecution.residual (W.union X) B d) R}) hd,
      ← tsum_groupoidWeight_fibre hAB wX wW hc₀]
    refine tsum_congr fun c => Set.indicator_of_mem ?_ _
    have h1 := EnrichedObject.residual_expansionClass hAB c.1
    rw [c.2] at h1
    exact h1.symm.trans hd
  · rw [Set.indicator_of_notMem (s := {d | LabelledClause.Variant
      (EnrichedExecution.residual (W.union X) B d) R}) hd]
    refine ENNReal.tsum_eq_zero.2 fun c => Set.indicator_of_notMem (fun hc => hd ?_) _
    have h1 := EnrichedObject.residual_expansionClass hAB c.1
    rw [c.2] at h1
    exact h1.trans hc

end Adequacy

end Contraction
