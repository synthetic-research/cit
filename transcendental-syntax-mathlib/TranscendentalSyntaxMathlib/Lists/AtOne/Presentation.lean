import TranscendentalSyntaxMathlib.Lists.AtOne.Series
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Colourings
import TranscendentalSyntax.Execution.Reindexing

/-!
# Presentation invariance at 1

Paper III at 964c2c6a, Lemma 2.6 (LOG-006), rule (X1) at 1: the execution `σ_R` may be computed
with any programme that presents `σ`, with any set of indices and weights in `[0, ∞]`. The proof
here works in `[0, ∞]` directly, with bijections of classes and an orbit count, and uses no
graded series.

* **Automorphisms under moved positions** (`autCard_movePositions`). The core's
  `Interaction.movePositions` moves the ends of the links of an interaction along a bijection of
  positions for each index, and keeps the instances; it keeps the number of automorphisms. The
  core's `Interaction.Iso.movePositions` carries automorphisms with their maps of instances.
* **Lists of one configuration** (`Programme.execution_eq_of_variant`). Replacing each list by a
  variant of it does not change the execution: the core's correspondence
  `Execution.Correspondence.ofVariant` is a bijection of classes that keeps residuals up to
  variants, hence as configurations; it keeps the instances, so the weights, and the numbers of
  automorphisms.
* **Merging indices** (`Programme.execution_eq_of_reindex`). Let `e : I → J` carry each list of
  `P` to the list of `Q` at its image, and let the weight of `Q` at `j` be the sum, in `[0, ∞]`,
  of the weights of `P` at the indices over `j`: a sum that may be infinite, over a fibre that
  may be infinite. Then `P` and `Q` have the same execution. Relabelling instances along `e`
  (the core's `Interaction.reindex`) maps the classes of `P` onto those of `Q`
  (`coarseClass`), keeping residuals. Over a class `[Γ]` of `Q`, the classes of `P` are the
  orbits of `Aut Γ` on the *colourings* of `Γ`, the choices of an index over the index of each
  instance (the package's `QuantitativeZeta.Colouring`, with its orbit count
  `QuantitativeZeta.colour_orbit_card`). Summing over the colourings gives
  `∑ w(Γ')/|Aut Γ'| = (∏_γ ∑_{i ↦ i_γ} w_i)/|Aut Γ| = w'(Γ)/|Aut Γ|` over the fibre
  (`tsum_classWeight_fibre`), with the product of sums in `[0, ∞]`
  (`tsum_pi_fin_prod`).
* **(X1)** (`Programme.execution_eq_series_execution`, `Programme.Presents.execution_eq`). A
  programme `P` executes as the programme of the series it presents: replace each list by the
  fixed list of its configuration, then merge the indices along the map to their
  configurations. So every programme that presents `σ`, with any index type and any weights in
  `[0, ∞]`, executes to `σ_R`; in particular Paper III's programme of the clauses does
  (`Series.execution_eq_clauseProgramme`).

The part of (X1) on graded series and values at `z = 1` is not formalised here.

Core declarations used: `Interaction.movePositions`, `Interaction.Iso.movePositions`,
`Interaction.movePositions_movePositions`, `Execution.Correspondence.ofVariant`,
`Interaction.reindex`, `Interaction.complete_reindex_closed_iff`,
`Interaction.admissible_reindex_iff`, `Interaction.solvable_reindex_iff`,
`Interaction.resolvent_reindex`,
`Interaction.Isomorphic.reindex`, `Execution.mk_eq_mk_iff`. Package declarations used:
`InstanceIso`, `InstanceIso.autCard`, `InstanceIso.toIso`, `InstanceIso.ofIso`,
`isomorphic_iff_nonempty_instanceIso`, `interactionWeight`, `groupoidWeight`, and from
`TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Colourings` the colourings `Colouring`, `colourInteraction`,
`colour_reindex`, `colour_orbit_iff`, `colour_orbit_card`, `exists_colour_of_reindex_iso`,
`colour_index_symm`, `colourPos`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax
open scoped ENNReal

universe u u' v

/-! ## Products of sums in `[0, ∞]` -/

/-- The sum, over the choices of one element in each of finitely many types, of the product of
their weights is the product of the sums of the weights, in `[0, ∞]`. -/
theorem tsum_pi_fin_prod : ∀ (n : ℕ) (F : Fin n → Type u') (g : ∀ k, F k → ℝ≥0∞),
    ∑' f : (∀ k, F k), ∏ k, g k (f k) = ∏ k, ∑' x : F k, g k x
  | 0, F, g => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have : Unique (∀ k : Fin 0, F k) := Pi.uniqueOfIsEmpty F
    rw [tsum_eq_single (default : ∀ k : Fin 0, F k) fun f hf => absurd (Subsingleton.elim f _) hf]
  | n + 1, F, g => by
    rw [← (Fin.consEquiv F).tsum_eq]
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [tsum_prod', ← tsum_pi_fin_prod n (fun k => F k.succ) (fun k => g k.succ),
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    dsimp only
    exact ENNReal.tsum_mul_left

/-! ## Automorphisms under moved positions -/

section MovePositions

variable {ι : Type u}

theorem linksAtInstances_movePositions (π : ι → ℕ → ℕ) {δ : Interaction ι}
    (hδ : LinksAtInstances δ) : LinksAtInstances (δ.movePositions π) := by
  intro l' hl'
  rw [Interaction.movePositions_links] at hl'
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
  simpa using hδ l hl

theorem inst_lt_of_linksAtInstances {δ : Interaction ι} (hδ : LinksAtInstances δ)
    {o : Occurrence} (ho : o ∈ δ.endpoints) : o.inst < δ.instances.length := by
  obtain ⟨l, hl, rfl | rfl⟩ := Interaction.mem_endpoints.1 ho
  · exact (hδ l hl).1
  · exact (hδ l hl).2

/-- Moving positions carries the automorphisms of an interaction injectively. -/
theorem autCard_le_movePositions (π : ι → ℕ → ℕ) {δ : Interaction ι}
    (hδ : LinksAtInstances δ) :
    InstanceIso.autCard δ ≤ InstanceIso.autCard (δ.movePositions π) := by
  have h₁ : ∀ o ∈ δ.endpoints, o.inst < δ.instances.length :=
    fun _ ho => inst_lt_of_linksAtInstances hδ ho
  let F : InstanceIso δ δ → InstanceIso (δ.movePositions π) (δ.movePositions π) := fun f =>
    InstanceIso.ofIso (Interaction.Iso.movePositions π (f.toIso hδ hδ) h₁ h₁)
  refine Nat.card_le_card_of_injective F fun f g hfg => InstanceIso.ext (Equiv.ext fun n => ?_)
  have := congrArg (fun h : InstanceIso (δ.movePositions π) (δ.movePositions π) =>
    (h.toEquiv ⟨n.1, n.2⟩ : ℕ)) hfg
  change (f.toIso hδ hδ).toFun n = (g.toIso hδ hδ).toFun n at this
  rw [InstanceIso.toIso_toFun_of_lt f hδ hδ n.2, InstanceIso.toIso_toFun_of_lt g hδ hδ n.2]
    at this
  exact Fin.ext this

/-- **Moving positions keeps the number of automorphisms**, when the positions move along
bijections. -/
theorem autCard_movePositions {π π' : ι → ℕ → ℕ} (hinv : ∀ i k, π' i (π i k) = k)
    {δ : Interaction ι} (hδ : LinksAtInstances δ) :
    InstanceIso.autCard (δ.movePositions π) = InstanceIso.autCard δ := by
  refine le_antisymm ?_ (autCard_le_movePositions π hδ)
  have := autCard_le_movePositions π' (linksAtInstances_movePositions π hδ)
  rwa [Interaction.movePositions_movePositions hinv] at this

/-- The correspondence of variants keeps the number of automorphisms. -/
theorem autCard_ofVariant {Symbol : Type v} [DecidableEq Symbol] {P Q : ι → Clause Symbol}
    (hv : ∀ i, Clause.Variant (P i) (Q i)) (A : Symbol → Prop) (c : Completion)
    {δ : Interaction ι} (hδ : LinksAtInstances δ) :
    InstanceIso.autCard ((Execution.Correspondence.ofVariant hv A c).toFun δ) =
      InstanceIso.autCard δ :=
  autCard_movePositions (fun i => (Classical.choice (hv i).renaming).posInv_pos) hδ

end MovePositions

/-! ## Lists of one configuration -/

namespace Programme

variable {Symbol : Type v} [DecidableEq Symbol] {I : Type u}

/-- A bijection of classes that keeps residuals and weights keeps the execution. The two
executions may be on different sets of symbols. -/
theorem execution_eq_of_equiv {J : Type u'} {P : Programme Symbol I} {Q : Programme Symbol J}
    {R R' : Set Symbol}
    (f : Execution P.clause (· ∈ R) .closed ≃ Execution Q.clause (· ∈ R') .closed)
    (hres : ∀ κ, Q.residual R' (f κ) = P.residual R κ)
    (hwt : ∀ κ, Q.classWeight R' (f κ) = P.classWeight R κ) :
    P.execution R = Q.execution R' := by
  funext D
  rw [execution_apply, execution_apply]
  let f' := f.subtypeEquiv (p := fun κ => P.residual R κ = D)
    (q := fun κ => Q.residual R' κ = D) fun κ => by rw [hres]
  calc ∑' κ : {κ // P.residual R κ = D}, P.classWeight R κ
      = ∑' κ : {κ // P.residual R κ = D}, Q.classWeight R' (f' κ) :=
        tsum_congr fun κ => (hwt κ.1).symm
    _ = _ := f'.tsum_eq (fun κ' : {κ' // Q.residual R' κ' = D} => Q.classWeight R' κ'.1)

/-- **Lists of one configuration execute alike.** Replacing each list of a programme by a variant
of it, with the same weights, does not change the execution. -/
theorem execution_eq_of_variant {P Q : Programme Symbol I}
    (hv : ∀ i, Clause.Variant (P.clause i) (Q.clause i)) (hw : P.weight = Q.weight)
    (R : Set Symbol) : P.execution R = Q.execution R := by
  refine execution_eq_of_equiv (Equiv.ofBijective _
    ⟨(Execution.Correspondence.ofVariant hv (· ∈ R) .closed).execution_injective,
      (Execution.Correspondence.ofVariant hv (· ∈ R) .closed).execution_surjective⟩)
    (fun κ => ?_) (fun κ => ?_)
  · exact mk_eq_mk_of_clauseVariant
      ((Execution.Correspondence.ofVariant hv (· ∈ R) .closed).resolvent_execution κ)
  · induction κ using Quotient.inductionOn with
    | h δ =>
      show Q.classWeight R (Execution.mk Q.clause (· ∈ R) .closed
          ((Execution.Correspondence.ofVariant hv (· ∈ R) .closed).toFun δ.1)
          ((Execution.Correspondence.ofVariant hv (· ∈ R) .closed).accepted_toFun δ.1 δ.2)) =
        P.classWeight R (Execution.mk P.clause (· ∈ R) .closed δ.1 δ.2)
      rw [classWeight_mk, classWeight_mk, hw]
      unfold groupoidWeight
      rw [autCard_ofVariant hv _ _ (linksAtInstances_of_admissible δ.2.admissible)]
      rfl

end Programme

/-! ## Merging indices -/

section Merging

variable {Symbol : Type v} {I : Type u} {J : Type u'}
  {P : Programme Symbol I} {Q : Programme Symbol J} {e : I → J}

/-- Under closure, relabelling the instances along a map that carries lists to lists keeps
completeness: the core's `Interaction.complete_reindex_closed_iff`, for programmes. -/
theorem complete_reindex_closed_iff (he : ∀ i, Q.clause (e i) = P.clause i) (A : Symbol → Prop)
    (δ : Interaction I) :
    (δ.reindex e).Complete Q.clause A .closed ↔ δ.Complete P.clause A .closed :=
  Interaction.complete_reindex_closed_iff he A δ

/-- Under closure, relabelling the instances along a map that carries lists to lists keeps
acceptance. No surjectivity is needed, unlike structural maximality. -/
theorem accepted_reindex_closed_iff (he : ∀ i, Q.clause (e i) = P.clause i) (A : Symbol → Prop)
    (δ : Interaction I) :
    (δ.reindex e).Accepted Q.clause A .closed ↔ δ.Accepted P.clause A .closed :=
  ⟨fun h => ⟨(Interaction.admissible_reindex_iff he A δ).1 h.admissible,
      (Interaction.solvable_reindex_iff he δ).1 h.solvable,
      (complete_reindex_closed_iff he A δ).1 h.complete⟩,
    fun h => ⟨(Interaction.admissible_reindex_iff he A δ).2 h.admissible,
      (Interaction.solvable_reindex_iff he δ).2 h.solvable,
      (complete_reindex_closed_iff he A δ).2 h.complete⟩⟩

variable (he : ∀ i, Q.clause (e i) = P.clause i) (R : Set Symbol)

/-- The class of `Q` of the relabelling of a representative: the map of classes along `e`. -/
noncomputable def coarseClass :
    Execution P.clause (· ∈ R) .closed → Execution Q.clause (· ∈ R) .closed :=
  Quotient.lift
    (fun δ => Execution.mk Q.clause (· ∈ R) .closed (δ.1.reindex e)
      ((accepted_reindex_closed_iff he _ δ.1).2 δ.2))
    fun _ _ h => Quotient.sound (Interaction.Isomorphic.reindex e h)

theorem coarseClass_mk {δ : Interaction I} (h : δ.Accepted P.clause (· ∈ R) .closed) :
    coarseClass he R (Execution.mk P.clause (· ∈ R) .closed δ h) =
      Execution.mk Q.clause (· ∈ R) .closed (δ.reindex e)
        ((accepted_reindex_closed_iff he _ δ).2 h) :=
  rfl

/-- The map of classes keeps residuals. -/
theorem residual_coarseClass [DecidableEq Symbol] (c : Execution P.clause (· ∈ R) .closed) :
    Q.residual R (coarseClass he R c) = P.residual R c := by
  induction c using Quotient.inductionOn with
  | h δ =>
    change Q.residual R (Execution.mk Q.clause (· ∈ R) .closed (δ.1.reindex e) _) =
      P.residual R (Execution.mk P.clause (· ∈ R) .closed δ.1 δ.2)
    rw [Programme.residual_mk, Programme.residual_mk, Interaction.resolvent_reindex he]

section Fibre

open QuantitativeZeta

variable (d : Execution Q.clause (· ∈ R) .closed)

/-- The representative of a class of `Q`. -/
local notation "Γ" => Execution.rep Q.clause (fun x => x ∈ R) Completion.closed d

include he in
theorem colour_accepted (f : Colouring e Γ) :
    (colourInteraction e Γ f).Accepted P.clause (· ∈ R) .closed :=
  (accepted_reindex_closed_iff he _ _).1
    (by rw [colour_reindex]; exact Execution.rep_accepted Q.clause (· ∈ R) .closed d)

/-- The class of `P` of a colouring of the representative of `d`. -/
noncomputable def colourClass (f : Colouring e Γ) : Execution P.clause (· ∈ R) .closed :=
  Execution.mk P.clause (· ∈ R) .closed (colourInteraction e Γ f) (colour_accepted he R d f)

theorem coarseClass_colourClass (f : Colouring e Γ) :
    coarseClass he R (colourClass he R d f) = d := by
  unfold colourClass
  rw [coarseClass_mk]
  conv_rhs => rw [← Execution.mk_out Q.clause (· ∈ R) .closed d]
  refine Quotient.sound ?_
  change Interaction.Isomorphic ((colourInteraction e Γ f).reindex e) Γ
  rw [colour_reindex]
  exact Interaction.Isomorphic.refl _

/-- Every class over `d` is the class of a colouring. -/
theorem exists_colourClass_eq {c : Execution P.clause (· ∈ R) .closed}
    (hc : coarseClass he R c = d) : ∃ f : Colouring e Γ, colourClass he R d f = c := by
  induction c using Quotient.inductionOn with
  | h δ =>
    have hd : Execution.mk Q.clause (· ∈ R) .closed (δ.1.reindex e)
        ((accepted_reindex_closed_iff he _ δ.1).2 δ.2) =
        Execution.mk Q.clause (· ∈ R) .closed Γ
          (Execution.rep_accepted Q.clause (· ∈ R) .closed d) :=
      hc.trans (Execution.mk_out Q.clause (· ∈ R) .closed d).symm
    obtain ⟨iso⟩ := (Execution.mk_eq_mk_iff _ _).1 hd
    obtain ⟨f, ⟨g⟩⟩ := exists_colour_of_reindex_iso e Γ δ.1 (InstanceIso.ofIso iso.symm)
    refine ⟨f, Quotient.sound ?_⟩
    exact (isomorphic_iff_nonempty_instanceIso
      (linksAtInstances_of_admissible (colour_accepted he R d f).admissible)
      (linksAtInstances_of_admissible δ.2.admissible)).2 ⟨g⟩

/-- Two colourings give the same class exactly when they lie in one orbit of `Aut Γ`. -/
theorem colourClass_eq_iff (f f' : Colouring e Γ) :
    colourClass he R d f' = colourClass he R d f ↔
      f' ∈ MulAction.orbit (InstanceIso Γ Γ) f := by
  rw [colour_orbit_iff, colourClass, colourClass, Execution.mk_eq_mk_iff,
    isomorphic_iff_nonempty_instanceIso
      (linksAtInstances_of_admissible (colour_accepted he R d f').admissible)
      (linksAtInstances_of_admissible (colour_accepted he R d f).admissible)]
  exact ⟨fun ⟨g⟩ => ⟨g.symm⟩, fun ⟨g⟩ => ⟨g.symm⟩⟩

/-- The weight of the interaction of a colouring: the product of the weights of the chosen
indices. -/
theorem interactionWeight_colourInteraction (f : Colouring e Γ) :
    interactionWeight P.weight (colourInteraction e Γ f) =
      ∏ n : Fin (Γ).instances.length, P.weight (f n).1 := by
  unfold interactionWeight
  rw [← Fin.prod_univ_fun_getElem]
  refine Fintype.prod_equiv (colourPos e Γ f).symm _ _ fun n => ?_
  exact congrArg P.weight (colour_index_symm e Γ f n)

/-- The sum over the colourings of their weights is the weight of `Γ` with the merged
weights. -/
theorem tsum_interactionWeight_colour
    (hw : ∀ j, Q.weight j = ∑' i : {i // e i = j}, P.weight i) :
    ∑' f : Colouring e Γ, interactionWeight P.weight (colourInteraction e Γ f) =
      interactionWeight Q.weight Γ := by
  calc ∑' f : Colouring e Γ, interactionWeight P.weight (colourInteraction e Γ f)
      = ∑' f : Colouring e Γ, ∏ n : Fin (Γ).instances.length, P.weight (f n).1 :=
        tsum_congr fun f => interactionWeight_colourInteraction R d f
    _ = ∏ n : Fin (Γ).instances.length,
          ∑' x : {i : I // e i = (Γ).instances[n]}, P.weight x.1 :=
        tsum_pi_fin_prod _ (fun n => {i : I // e i = (Γ).instances[n]}) (fun _ x => P.weight x.1)
    _ = ∏ n : Fin (Γ).instances.length, Q.weight (Γ).instances[n] :=
        Finset.prod_congr rfl fun n _ => (hw _).symm
    _ = interactionWeight Q.weight Γ := Fin.prod_univ_fun_getElem _ _

/-- Over one class of the fibre, the colourings of that class weigh, divided by `|Aut Γ|`, the
weight of the class. -/
theorem tsum_colour_fibre (f₀ : Colouring e Γ) :
    ∑' f : {f : Colouring e Γ // colourClass he R d f = colourClass he R d f₀},
        interactionWeight P.weight (colourInteraction e Γ f.1) / InstanceIso.autCard Γ =
      P.classWeight R (colourClass he R d f₀) := by
  have hW : ∀ f : {f : Colouring e Γ // colourClass he R d f = colourClass he R d f₀},
      interactionWeight P.weight (colourInteraction e Γ f.1) =
        interactionWeight P.weight (colourInteraction e Γ f₀) := by
    intro f
    obtain ⟨g⟩ :=
      (colour_orbit_iff e Γ f₀ f.1).1 ((colourClass_eq_iff he R d f₀ f.1).1 f.2)
    exact interactionWeight_eq g
  simp only [hW]
  rw [ENNReal.tsum_const]
  have horbit : {f : Colouring e Γ | colourClass he R d f = colourClass he R d f₀} =
      MulAction.orbit (InstanceIso Γ Γ) f₀ := by
    ext f
    exact colourClass_eq_iff he R d f₀ f
  have hfin : (MulAction.orbit (InstanceIso Γ Γ) f₀).Finite := Set.finite_range _
  have hcard : ENat.card {f : Colouring e Γ // colourClass he R d f = colourClass he R d f₀} =
      ((MulAction.orbit (InstanceIso Γ Γ) f₀).ncard : ℕ∞) := by
    rw [hfin.cast_ncard_eq, Set.encard, ← horbit]
    rfl
  have hcount := colour_orbit_card e Γ f₀
  have hN : (MulAction.orbit (InstanceIso Γ Γ) f₀).ncard ≠ 0 := by
    intro h0
    have := InstanceIso.autCard_pos Γ
    rw [← hcount, h0, zero_mul] at this
    exact lt_irrefl 0 this
  have hN0 : ((MulAction.orbit (InstanceIso Γ Γ) f₀).ncard : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hN
  rw [hcard, colourClass, Programme.classWeight_mk]
  unfold groupoidWeight
  rw [ENat.toENNReal_coe, ← hcount, Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl hN0) (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel hN0 (ENNReal.natCast_ne_top _), one_mul]

/-- **The fibre over a class.** With the merged weights, the classes of `P` over a class `d` of
`Q` weigh, together, the weight of `d`. -/
theorem tsum_classWeight_fibre (hw : ∀ j, Q.weight j = ∑' i : {i // e i = j}, P.weight i) :
    ∑' c : {c : Execution P.clause (· ∈ R) .closed // coarseClass he R c = d},
      P.classWeight R c = Q.classWeight R d := by
  let g : Colouring e Γ →
      {c : Execution P.clause (· ∈ R) .closed // coarseClass he R c = d} :=
    fun f => ⟨colourClass he R d f, coarseClass_colourClass he R d f⟩
  have hg : Function.Surjective g := fun c => by
    obtain ⟨f, hf⟩ := exists_colourClass_eq he R d c.2
    exact ⟨f, Subtype.ext hf⟩
  have key : ∀ c, P.classWeight R c.1 = ∑' f : {f // g f = c},
      interactionWeight P.weight (colourInteraction e Γ f.1) / InstanceIso.autCard Γ := by
    intro c
    obtain ⟨f₀, rfl⟩ := hg c
    refine (tsum_colour_fibre he R d f₀).symm.trans ?_
    exact (Equiv.subtypeEquivRight fun f =>
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩).tsum_eq
        (fun f : {f // g f = g f₀} =>
          interactionWeight P.weight (colourInteraction e Γ f.1) / InstanceIso.autCard Γ)
  calc ∑' c : {c : Execution P.clause (· ∈ R) .closed // coarseClass he R c = d},
        P.classWeight R c
      = ∑' c : {c : Execution P.clause (· ∈ R) .closed // coarseClass he R c = d},
          ∑' f : {f // g f = c},
            interactionWeight P.weight (colourInteraction e Γ f.1) / InstanceIso.autCard Γ :=
        tsum_congr key
    _ = ∑' p : (Σ c : {c : Execution P.clause (· ∈ R) .closed // coarseClass he R c = d},
          {f // g f = c}),
          interactionWeight P.weight (colourInteraction e Γ p.2.1) / InstanceIso.autCard Γ :=
        (tsum_sigma fun c (f : {f // g f = c}) =>
          interactionWeight P.weight (colourInteraction e Γ f.1) / InstanceIso.autCard Γ).symm
    _ = ∑' f : Colouring e Γ,
          interactionWeight P.weight (colourInteraction e Γ f) / InstanceIso.autCard Γ :=
        (Equiv.sigmaFiberEquiv g).tsum_eq fun f =>
          interactionWeight P.weight (colourInteraction e Γ f) / InstanceIso.autCard Γ
    _ = (∑' f : Colouring e Γ, interactionWeight P.weight (colourInteraction e Γ f)) *
          (InstanceIso.autCard Γ : ℝ≥0∞)⁻¹ := by
        simp only [div_eq_mul_inv]
        exact ENNReal.tsum_mul_right
    _ = Q.classWeight R d := by
        rw [tsum_interactionWeight_colour R d hw, Programme.classWeight, groupoidWeight,
          div_eq_mul_inv]

end Fibre

include he in
/-- **Merging indices.** If `e` carries each list of `P` to the list of `Q` at its image, and the
weight of `Q` at `j` is the sum of the weights of `P` over `j`, then `P` and `Q` have the same
execution. The fibres of `e` may be infinite, and the weights infinite. -/
theorem Programme.execution_eq_of_reindex [DecidableEq Symbol]
    (hw : ∀ j, Q.weight j = ∑' i : {i // e i = j}, P.weight i) :
    P.execution R = Q.execution R := by
  funext D
  rw [Programme.execution_eq_tsum, Programme.execution_eq_tsum,
    ← (Equiv.sigmaFiberEquiv (coarseClass he R)).tsum_eq, tsum_sigma']
  refine tsum_congr fun d => ?_
  simp only [Equiv.sigmaFiberEquiv_apply]
  by_cases hd : Q.residual R d = D
  · rw [Set.indicator_of_mem (s := {d | Q.residual R d = D}) hd,
      ← tsum_classWeight_fibre he R d hw]
    refine tsum_congr fun c => Set.indicator_of_mem ?_ _
    show P.residual R c.1 = D
    rw [← residual_coarseClass he R c.1, c.2, hd]
  · rw [Set.indicator_of_notMem (s := {d | Q.residual R d = D}) hd]
    refine tsum_eq_zero_iff.2 fun c => Set.indicator_of_notMem (fun hc => hd ?_) _
    have : P.residual R c.1 = D := hc
    rw [← residual_coarseClass he R c.1, c.2] at this
    exact this

end Merging

/-! ## (X1) -/

namespace Programme

variable {Symbol : Type v} [DecidableEq Symbol] {I : Type u}

/-- **A programme executes as the programme of the series it presents** (Paper III at 964c2c6a,
Lemma 2.6 (LOG-006), rule (X1) at 1): replace each list by the fixed list of its configuration,
then merge the indices along the map to their configurations. -/
theorem execution_eq_series_execution (P : Programme Symbol I) (R : Set Symbol) :
    P.execution R = P.series.execution R := by
  let P' : Programme Symbol I :=
    ⟨fun i => Configuration.out (Configuration.mk (P.clause i)), P.weight⟩
  have h₁ : P.execution R = P'.execution R :=
    execution_eq_of_variant (P := P) (Q := P') (fun i => clauseVariant_out_mk (P.clause i)) rfl R
  rw [h₁]
  exact execution_eq_of_reindex (P := P') (Q := P.series.programme)
    (e := fun i => Configuration.mk (P.clause i)) (fun _ => rfl) R fun _ => rfl

/-- **Rule (X1) at 1** (Paper III at 964c2c6a, Lemma 2.6 (LOG-006)): `σ_R` may be computed with
any programme that presents `σ`, whatever its set of indices, with weights in `[0, ∞]`. -/
theorem Presents.execution_eq {P : Programme Symbol I} {σ : Series Symbol} (h : P.Presents σ)
    (R : Set Symbol) : P.execution R = σ.execution R := by
  rw [execution_eq_series_execution, show P.series = σ from h]

/-- Two programmes that present the same series have the same execution. -/
theorem execution_eq_of_series_eq {J : Type u'} {P : Programme Symbol I} {Q : Programme Symbol J}
    (h : P.series = Q.series) (R : Set Symbol) : P.execution R = Q.execution R := by
  rw [execution_eq_series_execution, execution_eq_series_execution, h]

end Programme

namespace Series

variable {Symbol : Type u} [DecidableEq Symbol]

/-- Paper III's programme of the clauses of a series executes to its execution. -/
theorem execution_eq_clauseProgramme (σ : Series Symbol) (R : Set Symbol) :
    σ.clauseProgramme.execution R = σ.execution R :=
  (clauseProgramme_presents σ).execution_eq R

end Series

end Contraction.AtOne
