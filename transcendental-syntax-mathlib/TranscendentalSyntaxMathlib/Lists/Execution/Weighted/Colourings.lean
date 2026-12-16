import TranscendentalSyntaxMathlib.Analysis.FibreSum
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Weights
import TranscendentalSyntax.Execution.Labelled.Embedding
import TranscendentalSyntax.Execution.Reindexing

/-!
# Colourings of a coarse interaction

Let `e : I → J` map the indices of a refined family onto those of a coarse one. A *colouring* of a
coarse interaction `Γ` chooses, at each of its instances, an index over that instance's own
(`Colouring`): it refines the source labels independently at every instance, and gives a refined
interaction (`colourInteraction`).

* **Automorphisms.** The automorphisms of `Γ` act on its colourings (`colourAction`). An
  automorphism that carries one colouring to another is an isomorphism of the refined interactions
  (`colourIso`), and conversely (`coarseIso`). The automorphisms that keep a colouring are the
  automorphisms of its refined interaction (`colourStabilizerEquiv`), so the size of an orbit makes
  up for the change in the number of automorphisms (`colour_orbit_card`).
* **Classes.** Forgetting the refined labels maps the classes of the actual execution of the refined
  family to those of the coarse one (`coarseClass`). Over a coarse class, the refined classes are
  the classes of the colourings of a representative (`colourClass`, `colourClass_surjective_fibre`,
  `colourClass_image_eq_fibre`), and two colourings give the same class exactly when they are in one
  orbit (`colourClass_eq_iff`).
* **Weights.** The weight of the refined classes over a coarse class is its weight with the
  coefficients added up over each fibre of `e` (`colourClass_weighted_sum`), by the summation over
  colour assignments of `coloured_fibre_sum`; summed over all classes, this is
  `scalar_weightedExecution_aggregate`.

These declarations keep the namespace `QuantitativeZeta` of the module they come from,
`Lists/Observation/Zeta.lean`, until the names of the library are revised.
-/
namespace Contraction
namespace QuantitativeZeta

open TranscendentalSyntax
open scoped BigOperators ENNReal NNReal
universe v w
variable {Symbol : Type v} {M : Type w}

/-! ## Finite colour-assignment fibre summation

The remaining aggregation problem is different from deleting masked
weights: merging source labels changes stabilizers. The algebraic
identity below separates that orbit-counting obligation from the
product of sums of possible colours at each instance.
-/

theorem coloured_fibre_sum {N : Type*} [Fintype N] [DecidableEq N]
    {F : N → Type*} [∀ n, Fintype (F n)]
    {Y : Type*} [DecidableEq Y]
    (c : ((n : N) → F n) → Y) (W : Y → ℝ≥0∞)
    (w : (n : N) → F n → ℝ≥0∞) (a : Y → ℕ) (m : ℕ)
    (hw : ∀ f, W (c f) = ∏ n, w n (f n))
    (hcard : ∀ y ∈ Finset.univ.image c,
      (Finset.univ.filter fun f => c f = y).card * a y = m) :
    (∏ n, ∑ i : F n, w n i) / (m : ℝ≥0∞) =
      ∑ y ∈ Finset.univ.image c, W y / (a y : ℝ≥0∞) := by
  classical
  have he := QuantitativeCycle.weighted_fibre_sum c W a m hcard
  have hs : (∑ f, W (c f)) = ∏ n, ∑ i : F n, w n i := by
    calc (∑ f, W (c f)) = ∑ f : (n : N) → F n, ∏ n, w n (f n) :=
      Finset.sum_congr rfl (fun f _ => hw f)
    _ = _ := (Fintype.prod_sum w).symm
  rw [hs] at he
  exact he


/-! ## Colourings of a fixed coarse interaction -/

section Colourings
universe u u'
variable {I : Type u} {J : Type u'} (e : I → J) (Γ : Interaction J)

/-- A refinement of source labels, independently at every vertex of
the coarse interaction. No global section of e is required. -/
abbrev Colouring := (n : Fin Γ.instances.length) → {i : I // e i = Γ.instances[n]}

def colourInteraction (f : Colouring e Γ) : Interaction I :=
  ⟨List.ofFn (fun n => (f n).val),Γ.links⟩

theorem colour_length (f : Colouring e Γ) :
    (colourInteraction e Γ f).instances.length = Γ.instances.length := by
  simp [colourInteraction]

/-- Transport vertex indices without changing their numerical values. -/
def colourPos (f : Colouring e Γ) :
    Fin Γ.instances.length ≃ Fin (colourInteraction e Γ f).instances.length :=
  { toFun := fun n => ⟨n.val, (colour_length e Γ f).symm ▸ n.isLt⟩
    invFun := fun n => ⟨n.val, colour_length e Γ f ▸ n.isLt⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem colour_index (f : Colouring e Γ) (n : Fin Γ.instances.length) :
    (colourInteraction e Γ f).instances[colourPos e Γ f n] = (f n).val := by
  simp [colourInteraction,colourPos]
  rfl

theorem colour_index_symm (f : Colouring e Γ)
    (n : Fin (colourInteraction e Γ f).instances.length) :
    (colourInteraction e Γ f).instances[n] = (f ((colourPos e Γ f).symm n)).val := by
  have h := colour_index e Γ f ((colourPos e Γ f).symm n)
  simpa only [Equiv.apply_symm_apply] using h

theorem colour_reindex (f : Colouring e Γ) :
    (colourInteraction e Γ f).reindex e = Γ := by
  cases Γ with
  | mk L E =>
    change Interaction.mk ((List.ofFn (fun n => (f n).val)).map e) E =
      Interaction.mk L E
    congr 1
    rw [List.map_ofFn]
    apply List.ext_getElem
    · simp
    · intro n h₁ h₂
      simp only [List.getElem_ofFn]
      exact (f ⟨n,h₂⟩).property

/-- The coarse automorphism group acts by transporting each colour to
the image vertex; the inverse permutation reads the old colour. -/
instance colourAction : MulAction (InstanceIso Γ Γ) (Colouring e Γ) where
  smul g f n := ⟨(f (g.toEquiv.symm n)).val,
    (f (g.toEquiv.symm n)).property.trans (by
      have h := g.index_eq (g.toEquiv.symm n)
      simpa only [Equiv.apply_symm_apply] using h.symm)⟩
  one_smul f := by
    funext n
    apply Subtype.ext
    rfl
  mul_smul g h f := by
    funext n
    apply Subtype.ext
    rfl

theorem colour_smul_val (g : InstanceIso Γ Γ) (f : Colouring e Γ)
    (n : Fin Γ.instances.length) :
    ((g • f) n).val = (f (g.toEquiv.symm n)).val := rfl

/-- A coarse automorphism carrying one colouring to another is an
isomorphism between the two refined interactions. -/
def colourIso (f h : Colouring e Γ) (g : InstanceIso Γ Γ)
    (hg : g • f = h) :
    InstanceIso (colourInteraction e Γ f) (colourInteraction e Γ h) where
  toEquiv := (colourPos e Γ f).symm.trans (g.toEquiv.trans (colourPos e Γ h))
  index_eq n := by
    let m := (colourPos e Γ f).symm n
    change (colourInteraction e Γ h).instances[colourPos e Γ h (g.toEquiv m)] =
      (colourInteraction e Γ f).instances[n]
    have hh := colour_index e Γ h (g.toEquiv m)
    have hf := colour_index_symm e Γ f n
    have he : (h (g.toEquiv m)).val = (f m).val := by
      rw [← hg,colour_smul_val,Equiv.symm_apply_apply]
    exact hh.trans (he.trans hf.symm)
  linked_iff n m p q := by
    let n' := (colourPos e Γ f).symm n
    let m' := (colourPos e Γ f).symm m
    exact g.linked_iff n' m' p q

/-- Conversely, an isomorphism of refinements induces a coarse
automorphism with the same action on vertex positions. -/
def coarseIso (f h : Colouring e Γ)
    (g : InstanceIso (colourInteraction e Γ f) (colourInteraction e Γ h)) :
    InstanceIso Γ Γ where
  toEquiv := (colourPos e Γ f).trans (g.toEquiv.trans (colourPos e Γ h).symm)
  index_eq n := by
    let m := (colourPos e Γ h).symm (g.toEquiv (colourPos e Γ f n))
    have he := g.index_eq (colourPos e Γ f n)
    change (colourInteraction e Γ h).instances[g.toEquiv (colourPos e Γ f n)] =
      (colourInteraction e Γ f).instances[colourPos e Γ f n] at he
    have hh := colour_index_symm e Γ h (g.toEquiv (colourPos e Γ f n))
    have hf := colour_index e Γ f n
    have he' : (h m).val = (f n).val := hh.symm.trans (he.trans hf)
    exact (h m).property.symm.trans ((congrArg e he').trans (f n).property)
  linked_iff n m p q := by
    exact g.linked_iff (colourPos e Γ f n) (colourPos e Γ f m) p q

theorem coarseIso_smul (f h : Colouring e Γ)
    (g : InstanceIso (colourInteraction e Γ f) (colourInteraction e Γ h)) :
    coarseIso e Γ f h g • f = h := by
  funext n
  apply Subtype.ext
  rw [colour_smul_val]
  let m := (coarseIso e Γ f h g).toEquiv.symm n
  have he := g.index_eq (colourPos e Γ f m)
  have hm : g.toEquiv (colourPos e Γ f m) = colourPos e Γ h n := by
    have hh := (coarseIso e Γ f h g).toEquiv.apply_symm_apply n
    change (colourPos e Γ h).symm (g.toEquiv (colourPos e Γ f m)) = n at hh
    exact (Equiv.symm_apply_eq _).mp hh
  have hh := colour_index_symm e Γ h (g.toEquiv (colourPos e Γ f m))
  have hf := colour_index e Γ f m
  have he' := hh.symm.trans (he.trans hf)
  have he'' : (colourPos e Γ h).symm (g.toEquiv (colourPos e Γ f m)) = n := by
    rw [hm,Equiv.symm_apply_apply]
  rw [he''] at he'
  exact he'.symm

theorem colour_orbit_iff (f h : Colouring e Γ) :
    h ∈ MulAction.orbit (InstanceIso Γ Γ) f ↔
      Nonempty (InstanceIso (colourInteraction e Γ f) (colourInteraction e Γ h)) := by
  rw [MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g,hg⟩ => ⟨colourIso e Γ f h g hg⟩,
    fun ⟨g⟩ => ⟨coarseIso e Γ f h g,coarseIso_smul e Γ f h g⟩⟩


/-- Colour-preserving coarse automorphisms are exactly the refined
automorphisms. Both maps keep the same finite vertex permutation. -/
def colourStabilizerEquiv (f : Colouring e Γ) :
    MulAction.stabilizer (InstanceIso Γ Γ) f ≃
      InstanceIso (colourInteraction e Γ f) (colourInteraction e Γ f) where
  toFun g := colourIso e Γ f f g.val (MulAction.mem_stabilizer_iff.mp g.property)
  invFun g := ⟨coarseIso e Γ f f g,
    MulAction.mem_stabilizer_iff.mpr (coarseIso_smul e Γ f f g)⟩
  left_inv g := by
    apply Subtype.ext
    apply InstanceIso.ext
    apply Equiv.ext
    intro n
    change (colourPos e Γ f).symm
      (colourPos e Γ f (g.val.toEquiv
        ((colourPos e Γ f).symm (colourPos e Γ f n)))) = g.val.toEquiv n
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  right_inv g := by
    apply InstanceIso.ext
    apply Equiv.ext
    intro n
    change colourPos e Γ f
      ((colourPos e Γ f).symm (g.toEquiv
        (colourPos e Γ f ((colourPos e Γ f).symm n)))) = g.toEquiv n
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem colour_card_stabilizer (f : Colouring e Γ) :
    Nat.card (MulAction.stabilizer (InstanceIso Γ Γ) f) =
      InstanceIso.autCard (colourInteraction e Γ f) :=
  Nat.card_congr (colourStabilizerEquiv e Γ f)

/-- Finite colour orbit size compensates exactly for the change
of automorphism order. This uses the actual core interactions, not
an abstract replacement for their automorphism groups. -/
theorem colour_orbit_card (f : Colouring e Γ) :
    (MulAction.orbit (InstanceIso Γ Γ) f).ncard *
      InstanceIso.autCard (colourInteraction e Γ f) =
      InstanceIso.autCard Γ := by
  rw [← colour_card_stabilizer e Γ f,← MulAction.index_stabilizer,
    mul_comm,Subgroup.card_mul_index]
  rfl


/-- Every refined interaction whose forgotten labels are isomorphic
to the coarse representative is isomorphic to a colouring of that
representative. Pull the original labels back along the coarse
isomorphism; links are transported without changing port positions. -/
theorem exists_colour_of_reindex_iso (δ : Interaction I)
    (h : InstanceIso Γ (δ.reindex e)) :
    ∃ f : Colouring e Γ, Nonempty (InstanceIso (colourInteraction e Γ f) δ) := by
  have hlen : (δ.reindex e).instances.length = δ.instances.length := by simp
  let k : Fin (δ.reindex e).instances.length ≃ Fin δ.instances.length :=
    { toFun := fun n => ⟨n.val, hlen ▸ n.isLt⟩
      invFun := fun n => ⟨n.val, hlen.symm ▸ n.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g := h.toEquiv.trans k
  let f : Colouring e Γ := fun n =>
    ⟨δ.instances[g n],by
      have he := h.index_eq n
      change (δ.instances.map e)[(h.toEquiv n).val] = Γ.instances[n] at he
      rw [List.getElem_map] at he
      exact he⟩
  refine ⟨f,⟨{
    toEquiv := (colourPos e Γ f).symm.trans g
    index_eq := ?_
    linked_iff := ?_ }⟩⟩
  · intro n
    exact (colour_index_symm e Γ f n).symm
  · intro n m p q
    exact h.linked_iff ((colourPos e Γ f).symm n)
      ((colourPos e Γ f).symm m) p q

end Colourings


/-! ## Mapping actual interaction quotients -/

section CoarseClasses
universe u u'
variable {I : Type u} {J : Type u'}
variable (e : I → J) (P : I → Clause Symbol) (Q : J → Clause Symbol)
variable (he : ∀ i, Q (e i) = P i) (hs : Function.Surjective e)
variable (A : Symbol → Prop)

include he hs in
theorem coarse_accepted (δ : Interaction I)
    (h : (EnrichedObject.embed P).Accepted A δ) :
    (EnrichedObject.embed Q).Accepted A (δ.reindex e) :=
  EnrichedObject.accepted_embed.mpr
    ((Interaction.accepted_reindex_iff he hs A .maximal δ).mpr
      (EnrichedObject.accepted_embed.mp h))

include he hs in
/-- Forget the refined source labels on the actual execution
quotient. Surjectivity preserves the maximal partner condition. -/
def coarseClass :
    EnrichedExecution (EnrichedObject.embed P) A →
      EnrichedExecution (EnrichedObject.embed Q) A :=
  Quotient.lift
    (fun x => EnrichedExecution.mk _ A (x.val.reindex e)
      (coarse_accepted e P Q he hs A x.val x.property))
    (fun _ _ h => (EnrichedExecution.mk_eq_mk _ A).mpr
      (Interaction.Isomorphic.reindex e h))

theorem coarseClass_mk (δ : Interaction I)
    (h : (EnrichedObject.embed P).Accepted A δ) :
    coarseClass e P Q he hs A (EnrichedExecution.mk _ A δ h) =
      EnrichedExecution.mk _ A (δ.reindex e)
        (coarse_accepted e P Q he hs A δ h) := rfl

variable (Γ : Interaction J) (hΓ : (EnrichedObject.embed Q).Accepted A Γ)

include he hs hΓ in
theorem colour_accepted (f : Colouring e Γ) :
    (EnrichedObject.embed P).Accepted A (colourInteraction e Γ f) := by
  apply EnrichedObject.accepted_embed.mpr
  apply (Interaction.accepted_reindex_iff he hs A .maximal (colourInteraction e Γ f)).mp
  rw [colour_reindex e Γ f]
  exact EnrichedObject.accepted_embed.mp hΓ

include he hs hΓ in
/-- Assigning colours at all vertices gives an actual refined class
over the chosen coarse interaction. -/
def colourClass (f : Colouring e Γ) :
    EnrichedExecution (EnrichedObject.embed P) A :=
  EnrichedExecution.mk _ A (colourInteraction e Γ f)
    (colour_accepted e P Q he hs A Γ hΓ f)

theorem coarse_colourClass (f : Colouring e Γ) :
    coarseClass e P Q he hs A (colourClass e P Q he hs A Γ hΓ f) =
      EnrichedExecution.mk _ A Γ hΓ := by
  unfold colourClass
  rw [coarseClass_mk]
  apply (EnrichedExecution.mk_eq_mk _ A).mpr
  rw [colour_reindex e Γ f]
  exact Interaction.Isomorphic.refl Γ

/-- The fibres of the colour-to-class map are precisely the orbits
of the actual coarse automorphism group. -/
theorem colourClass_eq_iff (f g : Colouring e Γ) :
    colourClass e P Q he hs A Γ hΓ g = colourClass e P Q he hs A Γ hΓ f ↔
      g ∈ MulAction.orbit (InstanceIso Γ Γ) f := by
  unfold colourClass
  rw [EnrichedExecution.mk_eq_mk,colour_orbit_iff]
  have hf := linksAtInstances_of_admissible
    (EnrichedObject.accepted_embed.mp (colour_accepted e P Q he hs A Γ hΓ f)).admissible
  have hg := linksAtInstances_of_admissible
    (EnrichedObject.accepted_embed.mp (colour_accepted e P Q he hs A Γ hΓ g)).admissible
  exact ⟨fun h => (isomorphic_iff_nonempty_instanceIso hf hg).mp h.symm,
    fun h => ((isomorphic_iff_nonempty_instanceIso hf hg).mpr h).symm⟩


/-- The colour map covers the entire fibre of the actual quotient
map, not just a subset of conveniently represented interactions. -/
theorem colourClass_surjective_fibre
    (c : EnrichedExecution (EnrichedObject.embed P) A)
    (hc : coarseClass e P Q he hs A c = EnrichedExecution.mk _ A Γ hΓ) :
    ∃ f : Colouring e Γ, colourClass e P Q he hs A Γ hΓ f = c := by
  obtain ⟨δ,hδ,rfl⟩ := EnrichedExecution.exists_mk _ A c
  rw [coarseClass_mk] at hc
  have hiso := (EnrichedExecution.mk_eq_mk _ A).mp hc
  obtain ⟨h⟩ := hiso.symm
  obtain ⟨f,⟨g⟩⟩ := exists_colour_of_reindex_iso e Γ δ (InstanceIso.ofIso h)
  refine ⟨f,?_⟩
  unfold colourClass
  apply (EnrichedExecution.mk_eq_mk _ A).mpr
  exact ⟨g.toIso
    (linksAtInstances_of_admissible
      (EnrichedObject.accepted_embed.mp (colour_accepted e P Q he hs A Γ hΓ f)).admissible)
    (linksAtInstances_of_admissible (EnrichedObject.accepted_embed.mp hδ).admissible)⟩

/-- The image of the finite colouring space is exactly the quotient
fibre. In particular the fibre is finite whenever source-index fibres
are finite, even if the whole source family is infinite. -/
theorem colourClass_image_eq_fibre [Fintype (Colouring e Γ)]
    [DecidableEq (EnrichedExecution (EnrichedObject.embed P) A)] :
    (↑(Finset.univ.image (colourClass e P Q he hs A Γ hΓ)) :
      Set (EnrichedExecution (EnrichedObject.embed P) A)) =
    {c | coarseClass e P Q he hs A c = EnrichedExecution.mk _ A Γ hΓ} := by
  classical
  ext c
  simp only [Finset.mem_coe,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f,rfl⟩
    exact coarse_colourClass e P Q he hs A Γ hΓ f
  · exact colourClass_surjective_fibre e P Q he hs A Γ hΓ c


/-- The counting hypothesis of weighted fibre summation follows
from the actual coarse quotient map and its colour stabilizers. -/
theorem colourClass_card_fibre [Fintype (Colouring e Γ)]
    (f : Colouring e Γ) :
    letI := Classical.decEq (EnrichedExecution (EnrichedObject.embed P) A)
    (Finset.univ.filter (fun g =>
      colourClass e P Q he hs A Γ hΓ g = colourClass e P Q he hs A Γ hΓ f)).card *
      InstanceIso.autCard (EnrichedExecution.rep _ A
        (colourClass e P Q he hs A Γ hΓ f)) = InstanceIso.autCard Γ := by
  classical
  let F := Finset.univ.filter (fun g =>
    colourClass e P Q he hs A Γ hΓ g = colourClass e P Q he hs A Γ hΓ f)
  have hF : (↑F : Set (Colouring e Γ)) = MulAction.orbit (InstanceIso Γ Γ) f := by
    ext g
    simp only [F,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]
    exact colourClass_eq_iff e P Q he hs A Γ hΓ f g
  have hacc := colour_accepted e P Q he hs A Γ hΓ f
  have hrep := EnrichedExecution.rep_accepted (EnrichedObject.embed P) A
    (colourClass e P Q he hs A Γ hΓ f)
  have hiso := EnrichedExecution.isomorphic_rep (EnrichedObject.embed P) A
    (colourInteraction e Γ f) hacc
  have hcard := InstanceIso.autCard_eq_of_isomorphic
    (linksAtInstances_of_admissible (EnrichedObject.accepted_embed.mp hacc).admissible)
    (linksAtInstances_of_admissible (EnrichedObject.accepted_embed.mp hrep).admissible)
    hiso
  change F.card * InstanceIso.autCard (EnrichedExecution.rep _ A
    (colourClass e P Q he hs A Γ hΓ f)) = _
  rw [hcard,← Set.ncard_coe_finset,hF]
  exact colour_orbit_card e Γ f


/-- Aggregate weights in finite source-index fibres. The whole
index type need not be finite (e.g. an arbitrary unchanged test). -/
noncomputable def coarseWeight [∀ j : J, Fintype {i : I // e i = j}]
    (w : I → ℝ≥0∞) (j : J) : ℝ≥0∞ :=
  ∑ i : {i : I // e i = j}, w i.val

/-- The total weight of the refined classes over one coarse class
equals its groupoid weight with aggregated coefficients. The
finite image is the entire coarse fibre by colourClass_image_eq_fibre. -/
theorem colourClass_weighted_sum
    [∀ j : J, Fintype {i : I // e i = j}] (w : I → ℝ≥0∞) :
    letI := Classical.decEq (EnrichedExecution (EnrichedObject.embed P) A)
    groupoidWeight (coarseWeight e w) Γ =
      ∑ c ∈ Finset.univ.image (colourClass e P Q he hs A Γ hΓ),
        groupoidWeight w (EnrichedExecution.rep _ A c) := by
  classical
  let c := colourClass e P Q he hs A Γ hΓ
  let W (k : EnrichedExecution (EnrichedObject.embed P) A) :=
    interactionWeight w (EnrichedExecution.rep _ A k)
  let a (k : EnrichedExecution (EnrichedObject.embed P) A) :=
    InstanceIso.autCard (EnrichedExecution.rep _ A k)
  have hw (f : Colouring e Γ) : W (c f) =
      ∏ n : Fin Γ.instances.length, w (f n).val := by
    have ha := colour_accepted e P Q he hs A Γ hΓ f
    have hi := EnrichedExecution.isomorphic_rep (EnrichedObject.embed P) A
      (colourInteraction e Γ f) ha
    obtain ⟨g⟩ := hi
    change interactionWeight w (EnrichedExecution.rep _ A (EnrichedExecution.mk _ A (colourInteraction e Γ f) ha)) = _
    rw [interactionWeight_eq (InstanceIso.ofIso g)]
    unfold interactionWeight
    rw [← Fin.prod_univ_fun_getElem]
    refine Fintype.prod_equiv (colourPos e Γ f).symm _ _ (fun n => ?_)
    exact congrArg w (colour_index_symm e Γ f n)
  have hcard : ∀ y ∈ Finset.univ.image c,
      (Finset.univ.filter fun f => c f = y).card * a y =
        InstanceIso.autCard Γ := by
    intro y hy
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hy
    exact colourClass_card_fibre e P Q he hs A Γ hΓ f
  have hsum := coloured_fibre_sum c W (fun _ i => w i.val) a
    (InstanceIso.autCard Γ) hw hcard
  unfold groupoidWeight interactionWeight
  rw [← Fin.prod_univ_fun_getElem]
  exact hsum


/-- Empty labelled clauses are precisely those with empty values. -/
theorem labelled_values_nil_iff (R : LabelledClause Symbol) :
    R.values = [] ↔ R = [] := by
  cases R <;> simp [LabelledClause.values]

/-- Mutual instantiation preserves the empty labelled clause. -/
theorem labelled_variant_empty_iff (R : LabelledClause Symbol) :
    LabelledClause.Variant R [] ↔ R = [] := by
  constructor
  · intro h
    obtain ⟨ρ,hρ⟩ := h.1
    have hl := hρ.length_eq
    simpa [LabelledClause.instantiate] using hl
  · rintro rfl
    exact LabelledClause.Variant.refl _

/-- Exact ordered reindexing preserves the scalar residual fibre. -/
theorem coarseClass_scalar_iff [DecidableEq Symbol]
    (c : EnrichedExecution (EnrichedObject.embed P) A) :
    LabelledClause.Variant
      (EnrichedExecution.residual (EnrichedObject.embed P) A c) [] ↔
    LabelledClause.Variant
      (EnrichedExecution.residual (EnrichedObject.embed Q) A
        (coarseClass e P Q he hs A c)) [] := by
  obtain ⟨δ,hδ,rfl⟩ := EnrichedExecution.exists_mk _ A c
  rw [coarseClass_mk]
  have h₁ := EnrichedExecution.residual_mk (EnrichedObject.embed P) A δ hδ
  have h₂ := EnrichedExecution.residual_mk (EnrichedObject.embed Q) A
    (δ.reindex e) (coarse_accepted e P Q he hs A δ hδ)
  have hbare : (δ.reindex e).resolvent Q = δ.resolvent P :=
    Interaction.resolvent_reindex he δ
  have hv₁ := EnrichedObject.residual_embed_values (P := P) δ
  have hv₂ := EnrichedObject.residual_embed_values (P := Q) (δ.reindex e)
  have heq : (EnrichedObject.embed P).residual δ = [] ↔
      (EnrichedObject.embed Q).residual (δ.reindex e) = [] := by
    rw [← labelled_values_nil_iff,← labelled_values_nil_iff,hv₁,hv₂,hbare]
  constructor
  · intro h
    have hn := (labelled_variant_empty_iff _).mp (h₁.trans h)
    have hn' := heq.mp hn
    rw [hn'] at h₂
    exact h₂.symm
  · intro h
    have hn := (labelled_variant_empty_iff _).mp (h₂.trans h)
    have hn' := heq.mpr hn
    rw [hn'] at h₁
    exact h₁.symm

/-- The per-class finite sum is the unrestricted sum over the actual
coarse fibre. This is a change of indexing, not a convergence claim. -/
theorem coarseClass_tsum_fibre
    [∀ j : J, Fintype {i : I // e i = j}] (w : I → ℝ≥0∞)
    (d : EnrichedExecution (EnrichedObject.embed Q) A) :
    (∑' c : {c : EnrichedExecution (EnrichedObject.embed P) A //
      coarseClass e P Q he hs A c = d},
      groupoidWeight w (EnrichedExecution.rep _ A c.val)) =
      groupoidWeight (coarseWeight e w) (EnrichedExecution.rep _ A d) := by
  classical
  let Γ := EnrichedExecution.rep (EnrichedObject.embed Q) A d
  let hΓ := EnrichedExecution.rep_accepted (EnrichedObject.embed Q) A d
  let F := Finset.univ.image (colourClass e P Q he hs A Γ hΓ)
  have hF : (↑F : Set (EnrichedExecution (EnrichedObject.embed P) A)) =
      {c | coarseClass e P Q he hs A c = d} := by
    have h := colourClass_image_eq_fibre e P Q he hs A Γ hΓ
    rw [EnrichedExecution.mk_rep] at h
    exact h
  calc (∑' c : {c : EnrichedExecution (EnrichedObject.embed P) A //
        coarseClass e P Q he hs A c = d},
        groupoidWeight w (EnrichedExecution.rep _ A c.val)) =
      ∑' c : {c // c ∈ F}, groupoidWeight w (EnrichedExecution.rep _ A c.val) :=
        by
          change (∑' c : ({c | coarseClass e P Q he hs A c = d} :
            Set (EnrichedExecution (EnrichedObject.embed P) A)),
              groupoidWeight w (EnrichedExecution.rep _ A c.val)) =
            ∑' c : (↑F : Set (EnrichedExecution (EnrichedObject.embed P) A)),
              groupoidWeight w (EnrichedExecution.rep _ A c.val)
          rw [hF]
    _ = ∑ c ∈ F, groupoidWeight w (EnrichedExecution.rep _ A c) := by
      rw [tsum_fintype]
      simpa only [Finset.univ_eq_attach] using (Finset.sum_attach F (fun c => groupoidWeight w (EnrichedExecution.rep _ A c)))
    _ = groupoidWeight (coarseWeight e w) Γ :=
      (colourClass_weighted_sum e P Q he hs A Γ hΓ w).symm

include he hs in
/-- Global scalar aggregation for a surjective map of exactly equal
ordered clauses with finite source-index fibres. Infinite execution
sums, zero coefficients and infinite coefficients are all allowed. -/
theorem scalar_weightedExecution_aggregate [DecidableEq Symbol]
    [∀ j : J, Fintype {i : I // e i = j}] (w : I → ℝ≥0∞) :
    weightedExecution (EnrichedObject.embed P) w A [] =
      weightedExecution (EnrichedObject.embed Q) (coarseWeight e w) A [] := by
  rw [weightedExecution_eq_tsum,weightedExecution_eq_tsum,
    ← (Equiv.sigmaFiberEquiv (coarseClass e P Q he hs A)).tsum_eq,
    ENNReal.tsum_sigma']
  refine tsum_congr fun d => ?_
  simp only [Equiv.sigmaFiberEquiv_apply]
  by_cases hd : LabelledClause.Variant
      (EnrichedExecution.residual (EnrichedObject.embed Q) A d) []
  · rw [Set.indicator_of_mem (s := {d | LabelledClause.Variant
        (EnrichedExecution.residual (EnrichedObject.embed Q) A d) []}) hd,
      ← coarseClass_tsum_fibre e P Q he hs A w d]
    refine tsum_congr fun c => Set.indicator_of_mem ?_ _
    have h := coarseClass_scalar_iff e P Q he hs A c.val
    rw [c.property] at h
    exact h.mpr hd
  · rw [Set.indicator_of_notMem (s := {d | LabelledClause.Variant
        (EnrichedExecution.residual (EnrichedObject.embed Q) A d) []}) hd]
    refine ENNReal.tsum_eq_zero.2 fun c => Set.indicator_of_notMem (fun hc => hd ?_) _
    have h := coarseClass_scalar_iff e P Q he hs A c.val
    rw [c.property] at h
    exact h.mp hc

end CoarseClasses

end QuantitativeZeta
end Contraction
