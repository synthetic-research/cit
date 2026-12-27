import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Colourings
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Graded
import TranscendentalSyntax.Execution.Labelled.Union

/-!
# Merging the indices of a programme

Paper I (Structure) at main 53df42cb, Lemma A.11 (Merging, STR-401), its step on indices: let
`e : J → K` map the indices of a programme onto those of `Y`, each list going to the list at its
image, and let the weight of each index of `Y` be the sum, in `[0, ∞]`, of the weights of the
indices over it. Then the classes over the first programme weigh what the classes of `Y` weigh,
degree by degree. The fibres of `e` may be infinite, and the weights infinite. The programmes carry
no groups. `TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Transport` moves the links along
bijections of positions and assembles Lemma A.11 for unions `W + Z`.

* **Products of sums** (`tsum_pi_fin_prod`) and **automorphisms under moved positions**
  (`autCard_movePositions`), moved here from `Lists/AtOne/Presentation.lean`, which uses them for
  Paper III's rule (X1), and **isomorphisms under moved positions** (`isomorphic_movePositions`),
  new here.
* **Colourings** (`tsum_range_colour`). Over an interaction `Γ` of `Y`, a colouring chooses an index
  over the index of each instance (the package's `QuantitativeZeta.Colouring`). Let a map send the
  colourings to classes, two colourings to one class exactly when they lie in one orbit of
  `Aut Γ`, and give the class of a colouring the groupoid weight of its interaction. Then the
  classes of the colourings weigh `w'(Γ)/|Aut Γ|` together, with `w'` the merged weights: the
  colourings weigh `∏_v ∑_{i ↦ x_v} w_i = w'(Γ)` together (`tsum_interactionWeight_colour`), and
  the colourings of one class are one orbit, whose size makes up for the change in the number of
  automorphisms (`QuantitativeZeta.colour_orbit_card`, `tsum_orbit_colour`). This is the paper's
  fibred cardinality (Lemma `lem:fibred-cardinality`) in its weighted form in `[0, ∞]`, for the map
  that forgets the colours.
* **Merging along a map of indices.** The core's `Programme.reindexClass` sends the classes of
  `Y.reindex e` to those of `Y`. Over a class `d`, the classes are those of the colourings of its
  representative, so they weigh the groupoid weight of `d` with the merged weights
  (`tsum_groupoidWeight_reindexClass_fibre`). Summed over the fibres: for every set `S` of classes
  of `Y`, the classes sent into `S` weigh what `S` weighs
  (`tsum_groupoidWeight_reindexClass_preimage`); the map keeps degrees read along `e`
  (`classDegree_reindexClass`) and residuals up to variants, so the graded weighted executions
  agree at every degree and labelled clause (`gradedWeightedExecution_reindex`).

Core declarations used: `Programme.reindex`, `Programme.reindexClass`,
`Programme.reindexClass_mk`, `Programme.accepted_reindex_iff`, `Programme.residual_reindexClass`,
`ProgrammeExecution.mk_eq_mk`, `ProgrammeExecution.isomorphic_rep`, `Interaction.movePositions`,
`Interaction.Iso.movePositions`, `Interaction.movePositions_movePositions`. Package declarations
used: `InstanceIso`, `InstanceIso.autCard`, `isomorphic_iff_nonempty_instanceIso`,
`interactionWeight`, `groupoidWeight`, `groupoidWeight_rep_mk`, `interactionDegree_eq`,
`classDegree`, `gradedWeightedExecution`, `tsum_gradedWeightedExecution`, and from
`TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Colourings` the colourings `Colouring`,
`colourInteraction`, `colour_reindex`, `colour_orbit_iff`, `colour_orbit_card`,
`exists_colour_of_reindex_iso`, `colour_index_symm`, `colourPos`.
-/

namespace Contraction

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

/-- Moving positions keeps links that join instances. -/
theorem linksAtInstances_movePositions (π : ι → ℕ → ℕ) {δ : Interaction ι}
    (hδ : LinksAtInstances δ) : LinksAtInstances (δ.movePositions π) := by
  intro l' hl'
  rw [Interaction.movePositions_links] at hl'
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
  simpa using hδ l hl

/-- When the links join instances, every endpoint lies at an instance. -/
theorem inst_lt_of_linksAtInstances {δ : Interaction ι} (hδ : LinksAtInstances δ)
    {o : Occurrence} (ho : o ∈ δ.endpoints) : o.inst < δ.instances.length := by
  obtain ⟨l, hl, rfl | rfl⟩ := Interaction.mem_endpoints.1 ho
  · exact (hδ l hl).1
  · exact (hδ l hl).2

/-- Moving positions keeps isomorphisms between interactions whose links join instances. -/
theorem isomorphic_movePositions (π : ι → ℕ → ℕ) {δ₁ δ₂ : Interaction ι}
    (h₁ : LinksAtInstances δ₁) (h₂ : LinksAtInstances δ₂) (h : δ₁.Isomorphic δ₂) :
    (δ₁.movePositions π).Isomorphic (δ₂.movePositions π) :=
  h.elim fun f => ⟨Interaction.Iso.movePositions π f
    (fun _ ho => inst_lt_of_linksAtInstances h₁ ho) fun _ ho => inst_lt_of_linksAtInstances h₂ ho⟩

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

end MovePositions

/-! ## Colourings and the merged weights -/

section Colourings

open QuantitativeZeta

variable {I : Type u} {J : Type u'} {e : I → J} {Γ : Interaction J}

/-- The weight of the interaction of a colouring: the product of the weights of the chosen
indices. -/
theorem interactionWeight_colourInteraction (w : I → ℝ≥0∞) (f : Colouring e Γ) :
    interactionWeight w (colourInteraction e Γ f) = ∏ n : Fin Γ.instances.length, w (f n).1 := by
  unfold interactionWeight
  rw [← Fin.prod_univ_fun_getElem]
  refine Fintype.prod_equiv (colourPos e Γ f).symm _ _ fun n => ?_
  exact congrArg w (colour_index_symm e Γ f n)

/-- **The colourings weigh the merged weight**: when the weight of each index `j` is the sum of the
weights of the indices over `j`, the colourings of `Γ` weigh together the weight of `Γ`. -/
theorem tsum_interactionWeight_colour {w : I → ℝ≥0∞} {w' : J → ℝ≥0∞}
    (hw : ∀ j, w' j = ∑' i : {i // e i = j}, w i) :
    ∑' f : Colouring e Γ, interactionWeight w (colourInteraction e Γ f) =
      interactionWeight w' Γ := by
  calc ∑' f : Colouring e Γ, interactionWeight w (colourInteraction e Γ f)
      = ∑' f : Colouring e Γ, ∏ n : Fin Γ.instances.length, w (f n).1 :=
        tsum_congr fun f => interactionWeight_colourInteraction w f
    _ = ∏ n : Fin Γ.instances.length, ∑' x : {i : I // e i = Γ.instances[n]}, w x.1 :=
        tsum_pi_fin_prod _ (fun n => {i : I // e i = Γ.instances[n]}) (fun _ x => w x.1)
    _ = ∏ n : Fin Γ.instances.length, w' Γ.instances[n] :=
        Finset.prod_congr rfl fun n _ => (hw _).symm
    _ = interactionWeight w' Γ := Fin.prod_univ_fun_getElem _ _

/-- Over one orbit of `Aut Γ`, the colourings weigh, divided by `|Aut Γ|`, the groupoid weight of
the interaction of any one of them. -/
theorem tsum_orbit_colour (w : I → ℝ≥0∞) (f₀ : Colouring e Γ) :
    ∑' f : MulAction.orbit (InstanceIso Γ Γ) f₀,
        interactionWeight w (colourInteraction e Γ f.1) / InstanceIso.autCard Γ =
      groupoidWeight w (colourInteraction e Γ f₀) := by
  have hW : ∀ f : MulAction.orbit (InstanceIso Γ Γ) f₀,
      interactionWeight w (colourInteraction e Γ f.1) =
        interactionWeight w (colourInteraction e Γ f₀) := by
    intro f
    obtain ⟨g⟩ := (colour_orbit_iff e Γ f₀ f.1).1 f.2
    exact interactionWeight_eq g
  simp only [hW]
  rw [ENNReal.tsum_const]
  have hfin : (MulAction.orbit (InstanceIso Γ Γ) f₀).Finite := Set.finite_range _
  have hcard : ENat.card (MulAction.orbit (InstanceIso Γ Γ) f₀) =
      ((MulAction.orbit (InstanceIso Γ Γ) f₀).ncard : ℕ∞) := by
    rw [hfin.cast_ncard_eq]
    rfl
  have hcount := colour_orbit_card e Γ f₀
  have hN : (MulAction.orbit (InstanceIso Γ Γ) f₀).ncard ≠ 0 := by
    intro h0
    have := InstanceIso.autCard_pos Γ
    rw [← hcount, h0, zero_mul] at this
    exact lt_irrefl 0 this
  have hN0 : ((MulAction.orbit (InstanceIso Γ Γ) f₀).ncard : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hN
  rw [hcard]
  unfold groupoidWeight
  rw [ENat.toENNReal_coe, ← hcount, Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl hN0) (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel hN0 (ENNReal.natCast_ne_top _), one_mul]

/-- **The classes of the colourings** (Lemma `lem:fibred-cardinality` in `[0, ∞]`, for the map that
forgets the colours). Let `cl` send the colourings of `Γ` to classes, two colourings to one class
exactly when they lie in one orbit of `Aut Γ`, and let `wt` give the class of a colouring the
groupoid weight of its interaction. With the merged weights, the classes of the colourings weigh
together the groupoid weight of `Γ`. -/
theorem tsum_range_colour {C : Type*} {w : I → ℝ≥0∞} {w' : J → ℝ≥0∞}
    (hw : ∀ j, w' j = ∑' i : {i // e i = j}, w i) (cl : Colouring e Γ → C)
    (hcl : ∀ f f', cl f' = cl f ↔ f' ∈ MulAction.orbit (InstanceIso Γ Γ) f) (wt : C → ℝ≥0∞)
    (hwt : ∀ f, wt (cl f) = groupoidWeight w (colourInteraction e Γ f)) :
    ∑' c : Set.range cl, wt c = groupoidWeight w' Γ := by
  let g : Colouring e Γ → Set.range cl := fun f => ⟨cl f, f, rfl⟩
  have key : ∀ c : Set.range cl, wt c = ∑' f : {f // g f = c},
      interactionWeight w (colourInteraction e Γ f.1) / InstanceIso.autCard Γ := by
    rintro ⟨_, f₀, rfl⟩
    rw [hwt, ← tsum_orbit_colour w f₀]
    exact ((Equiv.subtypeEquivRight fun f => Subtype.ext_iff.trans (hcl f₀ f)).tsum_eq
      fun f : MulAction.orbit (InstanceIso Γ Γ) f₀ =>
        interactionWeight w (colourInteraction e Γ f.1) / InstanceIso.autCard Γ).symm
  calc ∑' c : Set.range cl, wt c
      = ∑' c : Set.range cl, ∑' f : {f // g f = c},
          interactionWeight w (colourInteraction e Γ f.1) / InstanceIso.autCard Γ :=
        tsum_congr key
    _ = ∑' p : (Σ c : Set.range cl, {f // g f = c}),
          interactionWeight w (colourInteraction e Γ p.2.1) / InstanceIso.autCard Γ :=
        (tsum_sigma fun c (f : {f // g f = c}) =>
          interactionWeight w (colourInteraction e Γ f.1) / InstanceIso.autCard Γ).symm
    _ = ∑' f : Colouring e Γ,
          interactionWeight w (colourInteraction e Γ f) / InstanceIso.autCard Γ :=
        (Equiv.sigmaFiberEquiv g).tsum_eq fun f =>
          interactionWeight w (colourInteraction e Γ f) / InstanceIso.autCard Γ
    _ = (∑' f : Colouring e Γ, interactionWeight w (colourInteraction e Γ f)) *
          (InstanceIso.autCard Γ : ℝ≥0∞)⁻¹ := by
        simp only [div_eq_mul_inv]
        exact ENNReal.tsum_mul_right
    _ = groupoidWeight w' Γ := by
        rw [tsum_interactionWeight_colour hw, groupoidWeight, div_eq_mul_inv]

end Colourings

/-! ## Merging along a map of indices -/

section Reindex

open QuantitativeZeta

variable {Symbol : Type v} [DecidableEq Symbol] {J K : Type u} {Y : Programme K Symbol}
  {e : J → K} {B : Symbol → Prop}

section Fibre

variable (d : ProgrammeExecution Y B)

/-- The representative of a class of `Y`. -/
local notation "Γ" => ProgrammeExecution.rep Y B d

omit [DecidableEq Symbol] in
/-- A colouring of the representative of `d` is accepted over `Y.reindex e`. -/
theorem colour_accepted_reindex (f : Colouring e Γ) :
    (Y.reindex e).Accepted B (colourInteraction e Γ f) :=
  Programme.accepted_reindex_iff.mpr
    (by rw [colour_reindex]; exact ProgrammeExecution.rep_accepted Y B d)

omit [DecidableEq Symbol] in
/-- The class over `Y.reindex e` of a colouring of the representative of `d`. -/
noncomputable def reindexColourClass (f : Colouring e Γ) : ProgrammeExecution (Y.reindex e) B :=
  ProgrammeExecution.mk _ B (colourInteraction e Γ f) (colour_accepted_reindex d f)

omit [DecidableEq Symbol] in
/-- The class of a colouring goes back to `d` under the class map along `e`. -/
theorem reindexClass_reindexColourClass (f : Colouring e Γ) :
    Programme.reindexClass B (reindexColourClass d f) = d := by
  unfold reindexColourClass
  rw [Programme.reindexClass_mk]
  conv_rhs => rw [← ProgrammeExecution.mk_rep Y B d]
  refine (ProgrammeExecution.mk_eq_mk Y B).mpr ?_
  rw [colour_reindex]
  exact Interaction.Isomorphic.refl _

omit [DecidableEq Symbol] in
/-- Every class over `d` is the class of a colouring. -/
theorem exists_reindexColourClass_eq {c : ProgrammeExecution (Y.reindex e) B}
    (hc : Programme.reindexClass B c = d) : ∃ f : Colouring e Γ, reindexColourClass d f = c := by
  obtain ⟨δ, h, rfl⟩ := ProgrammeExecution.exists_mk _ B c
  rw [Programme.reindexClass_mk] at hc
  have hd : ProgrammeExecution.mk Y B (δ.reindex e) (Programme.accepted_reindex_iff.mp h) =
      ProgrammeExecution.mk Y B Γ (ProgrammeExecution.rep_accepted Y B d) :=
    hc.trans (ProgrammeExecution.mk_rep Y B d).symm
  obtain ⟨iso⟩ := (ProgrammeExecution.mk_eq_mk Y B).1 hd
  obtain ⟨f, ⟨g⟩⟩ := exists_colour_of_reindex_iso e Γ δ (InstanceIso.ofIso iso.symm)
  refine ⟨f, (ProgrammeExecution.mk_eq_mk _ B).2 ?_⟩
  exact (isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_of_admissible (colour_accepted_reindex d f).admissible)
    (linksAtInstances_of_admissible h.admissible)).2 ⟨g⟩

omit [DecidableEq Symbol] in
/-- Two colourings give the same class exactly when they lie in one orbit of `Aut Γ`. -/
theorem reindexColourClass_eq_iff (f f' : Colouring e Γ) :
    reindexColourClass d f' = reindexColourClass d f ↔
      f' ∈ MulAction.orbit (InstanceIso Γ Γ) f := by
  rw [colour_orbit_iff, reindexColourClass, reindexColourClass, ProgrammeExecution.mk_eq_mk,
    isomorphic_iff_nonempty_instanceIso
      (linksAtInstances_of_admissible (colour_accepted_reindex d f').admissible)
      (linksAtInstances_of_admissible (colour_accepted_reindex d f).admissible)]
  exact ⟨fun ⟨g⟩ => ⟨g.symm⟩, fun ⟨g⟩ => ⟨g.symm⟩⟩

omit [DecidableEq Symbol] in
/-- **The fibre over a class.** With the merged weights, the classes of `Y.reindex e` over a class
`d` of `Y` weigh together the groupoid weight of `d`. -/
theorem tsum_groupoidWeight_reindexClass_fibre {w : J → ℝ≥0∞} {w' : K → ℝ≥0∞}
    (hw : ∀ k, w' k = ∑' j : {j // e j = k}, w j) :
    ∑' c : {c : ProgrammeExecution (Y.reindex e) B // Programme.reindexClass B c = d},
      groupoidWeight w (ProgrammeExecution.rep _ B c.1) = groupoidWeight w' Γ := by
  rw [← tsum_range_colour hw (reindexColourClass d) (reindexColourClass_eq_iff d)
    (fun c => groupoidWeight w (ProgrammeExecution.rep _ B c))
    fun f => groupoidWeight_rep_mk _ w B (colour_accepted_reindex d f)]
  exact (Equiv.subtypeEquivRight fun c => ⟨fun hc => exists_reindexColourClass_eq d hc,
    fun ⟨f, hf⟩ => hf ▸ reindexClass_reindexColourClass d f⟩).tsum_eq
      fun c : Set.range (reindexColourClass d) =>
        groupoidWeight w (ProgrammeExecution.rep _ B c.1)

end Fibre

omit [DecidableEq Symbol] in
/-- **The classes over a set of classes weigh what the set weighs**: for every set `S` of classes
of `Y`, with the merged weights, the classes of `Y.reindex e` sent into `S` weigh together what the
classes in `S` weigh. -/
theorem tsum_groupoidWeight_reindexClass_preimage {w : J → ℝ≥0∞} {w' : K → ℝ≥0∞}
    (hw : ∀ k, w' k = ∑' j : {j // e j = k}, w j) (S : Set (ProgrammeExecution Y B)) :
    ∑' c : {c : ProgrammeExecution (Y.reindex e) B // Programme.reindexClass B c ∈ S},
      groupoidWeight w (ProgrammeExecution.rep _ B c.1) =
      ∑' d : S, groupoidWeight w' (ProgrammeExecution.rep Y B d.1) := by
  show ∑' c : ↥(Programme.reindexClass B ⁻¹' S),
      groupoidWeight w (ProgrammeExecution.rep _ B c.1) = _
  rw [tsum_subtype (Programme.reindexClass B ⁻¹' S)
      (fun c => groupoidWeight w (ProgrammeExecution.rep (Y.reindex e) B c)),
    tsum_subtype S (fun d => groupoidWeight w' (ProgrammeExecution.rep Y B d)),
    ← (Equiv.sigmaFiberEquiv (Programme.reindexClass (X := Y) (f := e) B)).tsum_eq, tsum_sigma']
  refine tsum_congr fun d => ?_
  simp only [Equiv.sigmaFiberEquiv_apply]
  by_cases hd : d ∈ S
  · rw [Set.indicator_of_mem hd, ← tsum_groupoidWeight_reindexClass_fibre d hw]
    refine tsum_congr fun c => Set.indicator_of_mem ?_ _
    show Programme.reindexClass B c.1 ∈ S
    rw [c.2]
    exact hd
  · rw [Set.indicator_of_notMem hd]
    refine tsum_eq_zero_iff.2 fun c => Set.indicator_of_notMem (fun hc => hd ?_) _
    have hc' : Programme.reindexClass B c.1 ∈ S := hc
    rwa [c.2] at hc'

omit [DecidableEq Symbol] in
/-- The map of classes keeps degrees, read along `e` on `Y.reindex e`. -/
theorem classDegree_reindexClass (n : K → ℕ) (c : ProgrammeExecution (Y.reindex e) B) :
    classDegree Y B n (Programme.reindexClass B c) = classDegree (Y.reindex e) B (n ∘ e) c := by
  obtain ⟨δ, h, rfl⟩ := ProgrammeExecution.exists_mk _ B c
  obtain ⟨i₁⟩ := ProgrammeExecution.isomorphic_rep _ B δ h
  obtain ⟨i₂⟩ := ProgrammeExecution.isomorphic_rep Y B (δ.reindex e)
    (Programme.accepted_reindex_iff.mp h)
  unfold classDegree
  rw [Programme.reindexClass_mk, interactionDegree_eq (InstanceIso.ofIso i₂),
    interactionDegree_eq (InstanceIso.ofIso i₁)]
  show ((δ.instances.map e).map n).sum = (δ.instances.map (n ∘ e)).sum
  rw [List.map_map]

/-- **Merging the indices of a programme, graded** (Paper I, Lemma A.11, the step on indices):
with the merged weights and the degrees read along `e`, the graded weighted executions of
`Y.reindex e` and of `Y` agree at every degree and labelled clause. -/
theorem gradedWeightedExecution_reindex {w : J → ℝ≥0∞} {w' : K → ℝ≥0∞}
    (hw : ∀ k, w' k = ∑' j : {j // e j = k}, w j) (deg : K → ℕ) (n : ℕ)
    (R : LabelledClause Symbol) :
    gradedWeightedExecution (Y.reindex e) w (deg ∘ e) B n R =
      gradedWeightedExecution Y w' deg B n R := by
  have h : ∀ c : ProgrammeExecution (Y.reindex e) B,
      (LabelledClause.Variant (ProgrammeExecution.residual _ B c) R ∧
        classDegree _ B (deg ∘ e) c = n) ↔
      Programme.reindexClass B c ∈
        {d | LabelledClause.Variant (ProgrammeExecution.residual Y B d) R ∧
          classDegree Y B deg d = n} := by
    intro c
    rw [Set.mem_ofPred_eq, classDegree_reindexClass]
    exact and_congr_left' ⟨(Programme.residual_reindexClass c).symm.trans,
      (Programme.residual_reindexClass c).trans⟩
  unfold gradedWeightedExecution
  rw [← (Equiv.subtypeEquivRight h).symm.tsum_eq]
  exact tsum_groupoidWeight_reindexClass_preimage hw _

/-- **Merging the indices of a programme** (Paper I, Lemma A.11, the step on indices), summed over
the degrees: the weighted executions of `Y.reindex e` and of `Y` agree. -/
theorem weightedExecution_reindex {w : J → ℝ≥0∞} {w' : K → ℝ≥0∞}
    (hw : ∀ k, w' k = ∑' j : {j // e j = k}, w j) (R : LabelledClause Symbol) :
    weightedExecution (Y.reindex e) w B R = weightedExecution Y w' B R := by
  rw [← tsum_gradedWeightedExecution _ w (fun _ => 0), ← tsum_gradedWeightedExecution Y w'
    (fun _ => 0)]
  exact tsum_congr fun n => gradedWeightedExecution_reindex hw (fun _ => 0) n R

end Reindex

end Contraction
