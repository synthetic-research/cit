import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import TranscendentalSyntaxMathlib.Lists.Translation.Interactions

/-!
# The two groupoids of interactions are equivalent

The library has two types of interactions over a family `P : Family k Symbol I` (Definition 6.1
of the contraction paper) and symbols `A`:
* the core's `TranscendentalSyntax.Interaction I`, which lists its instances and its links;
* the package's `Contraction.Interaction P A` (Definition 6.2), a finite set of instances with a
  matching on `A` of their occurrences.

This module proves that, with their isomorphisms, they form equivalent groupoids, and that the
equivalence keeps acceptance, residuals, degrees, weights and automorphism groups.

## The two groupoids

* **The core's groupoid** (`InstanceIso.groupoid`) has the core's interactions as objects and the
  isomorphisms on the instances (`InstanceIso`) as morphisms, composed by `InstanceIso.trans`.
  The core's own `TranscendentalSyntax.Interaction.Iso` cannot serve: it stores two maps `ℕ → ℕ`
  constrained only on the instances, so its isomorphisms form a category that is not a groupoid
  (`exists_iso_trans_ne_refl`). Restricting them to the instances
  (`InstanceIso.ofIso`) keeps identities, composites and inverses (`InstanceIso.ofIso_refl`,
  `InstanceIso.ofIso_trans`, `InstanceIso.ofIso_symm`), and identifies `InstanceIso δ δ'` with the
  core's isomorphisms up to agreement on the instances (`InstanceIso.quotientEquiv`).
* **The package's groupoid** (`Interaction.Iso.groupoid`) has `Contraction.Interaction P A` as
  objects and `Contraction.Interaction.Iso` as morphisms. Its automorphisms form a group
  (`Interaction.Iso.instGroup`), with the convention of `InstanceIso.instGroup` and of Mathlib's
  `Aut`: `f * g` is `g` followed by `f`.

The groupoid laws are those of `Equiv` on both sides (`InstanceIso.trans_assoc`, …,
`Interaction.Iso.trans_symm`).

## The equivalence

The core's side is the full subgroupoid of the interactions whose links match literals on `A`
(`SequenceInteraction P A`, on the property `LinksMatch P.clause (· ∈ A)`), the domain of the
translation `Interaction.ofSequence`. It is a groupoid (`IsGroupoid`); it gets no `Groupoid`
instance of its own, which would be a second route to its category structure.

* **The functor** (`Interaction.ofSequenceFunctor`) sends `δ` to `ofSequence δ h` and an
  isomorphism on the instances `f` to `Interaction.isoOfInstanceIso h h' f`. It respects identities
  and composites (`Interaction.isoOfInstanceIso_refl`, `Interaction.isoOfInstanceIso_trans`).
* **It is fully faithful** (`Interaction.ofSequenceFullyFaithful`): on morphisms it is the
  bridge's bijection `Interaction.isoEquiv`.
* **It is essentially surjective**: every interaction `Γ` is isomorphic to the translation of its
  sequence, by the bridge's `Interaction.isoOfSequence` (`Interaction.exists_iso_ofSequence`).
* **The inverse functor** (`Interaction.toSequenceFunctor`) sends `Γ` to `Interaction.toSequence Γ`
  and an isomorphism `g` to `Interaction.isoEquivToSequence g`, which respects identities and
  composites (`Interaction.isoEquivToSequence_refl`, `Interaction.isoEquivToSequence_trans`).
  With the unit `Interaction.sequenceUnitIso` and the counit `Interaction.sequenceCounitIso`,
  built from `Interaction.isoOfSequence`, the two functors form an equivalence
  (`Interaction.sequenceEquivalence`; Mathlib's `Equivalence.mk` keeps the counit and adjusts the
  unit so that the triangle laws hold), and `Interaction.ofSequenceFunctor` is an equivalence
  (`Functor.IsEquivalence`).
* **Automorphism groups** are isomorphic as groups: `Interaction.autMulEquiv h` from
  `InstanceIso δ δ` to the automorphisms of `ofSequence δ h`, and
  `Interaction.autMulEquivToSequence Γ` from the automorphisms of `Γ` to
  `InstanceIso (toSequence Γ) (toSequence Γ)`.
* **The quantities**, for an object `X` and its image `F X`, restate the bridge's lemmas:
  acceptance under closure is connectedness, solvability and closedness
  (`Interaction.accepted_iff_ofSequenceFunctor`, by `Interaction.accepted_iff_ofSequence`); the
  residual of a solvable `X` is its resolvent (`Interaction.residual_ofSequenceFunctor`, by
  `Interaction.residual_ofSequence`); degrees, weights and numbers of automorphisms agree
  (`Interaction.degree_ofSequenceFunctor`, `Interaction.weight_ofSequenceFunctor`,
  `Interaction.autCard_ofSequenceFunctor`, by `Interaction.degree_ofSequence`,
  `Interaction.weight_ofSequence` and `Interaction.autCard_ofSequence`).
* **Accepted interactions.** Connected, solvable, closed interactions are closed under
  isomorphisms (`Interaction.acceptedOn`), so the equivalence restricts to the accepted
  interactions on both sides (`Interaction.acceptedEquivalence`). Like the bridge's
  `executionEquiv`, which is a bijection of isomorphism classes, it sends an accepted interaction
  to its translation; it also carries the isomorphisms.

## What the bridge proved, and what is new

The bridge (`TranscendentalSyntaxMathlib.Lists.Translation.Interactions`, `…Occurrences` and
`…Execution`, and `TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Automorphisms`) proved the
translations on objects both ways, the bijections of isomorphisms (`Interaction.isoEquiv`,
`Interaction.isoEquivToSequence`), both round trips up to isomorphism, the comparison of acceptance,
residuals, degrees, weights and numbers of automorphisms, the restriction and extension between the
core's isomorphisms and `InstanceIso`, and the bijection of isomorphism classes of execution
(`executionEquiv`). It did not show that its bijections of isomorphisms respect identities and
composites, so it gave bijections of isomorphism classes and equal numbers of automorphisms, not a
functor or an isomorphism of groups.

New here: the groupoid laws on both sides and the group of the package's automorphisms; that both
bijections of isomorphisms respect identities, composites and inverses; the naturality of the unit
and the counit; the equivalence in Mathlib's terms; the isomorphisms of automorphism groups; the
restriction to accepted interactions; and the place of the core's `Interaction.Iso` (a category
that is not a groupoid, whose quotient by agreement on the instances is the core's groupoid).

## Formulation

The equivalence is stated with Mathlib's category theory (`CategoryTheory.Groupoid`,
`CategoryTheory.Functor.FullyFaithful`, `CategoryTheory.Functor.EssSurj`,
`CategoryTheory.Functor.IsEquivalence`, `CategoryTheory.Equivalence`), on top of explicit statements
that need none of it: the functoriality lemmas, the group isomorphisms and
`Interaction.exists_iso_ofSequence`. The two sides have morphisms in different universes
(`InstanceIso` is in `Type`, `Contraction.Interaction.Iso` in the universe of `I`), which Mathlib's
functors and equivalences allow. The core does not depend on Mathlib, so the core's groupoid is an
instance declared here, on the core's type.
-/

namespace Contraction

open TranscendentalSyntax Configuration

universe u v

variable {k : Type*} {Symbol : Type u} {I : Type v}

/-! ## The core's groupoid: isomorphisms on the instances -/

namespace InstanceIso

variable {ι : Type*} {δ δ' δ'' δ''' : TranscendentalSyntax.Interaction ι}

theorem trans_assoc (f : InstanceIso δ δ') (g : InstanceIso δ' δ'') (h : InstanceIso δ'' δ''') :
    (f.trans g).trans h = f.trans (g.trans h) :=
  ext rfl

theorem refl_trans (f : InstanceIso δ δ') : (refl δ).trans f = f :=
  ext rfl

theorem trans_refl (f : InstanceIso δ δ') : f.trans (refl δ') = f :=
  ext rfl

theorem trans_symm (f : InstanceIso δ δ') : f.trans f.symm = refl δ :=
  ext (Equiv.self_trans_symm f.toEquiv)

theorem symm_trans (f : InstanceIso δ δ') : f.symm.trans f = refl δ' :=
  ext (Equiv.symm_trans_self f.toEquiv)

/-! ### The core's isomorphisms, restricted to the instances -/

/-- Restriction keeps identities. -/
theorem ofIso_refl (δ : TranscendentalSyntax.Interaction ι) :
    ofIso (TranscendentalSyntax.Interaction.Iso.refl δ) = refl δ :=
  ext rfl

/-- Restriction keeps composites. -/
theorem ofIso_trans (e : TranscendentalSyntax.Interaction.Iso δ δ')
    (e' : TranscendentalSyntax.Interaction.Iso δ' δ'') :
    ofIso (e.trans e') = (ofIso e).trans (ofIso e') :=
  ext rfl

/-- Restriction keeps inverses. -/
theorem ofIso_symm (e : TranscendentalSyntax.Interaction.Iso δ δ') :
    ofIso e.symm = (ofIso e).symm :=
  ext rfl

variable (δ δ') in
/-- Two isomorphisms of the core *agree on the instances* when their maps agree below the number of
instances of the source. -/
def agreement : Setoid (TranscendentalSyntax.Interaction.Iso δ δ') where
  r e e' := ∀ n < δ.instances.length, e.toFun n = e'.toFun n
  iseqv := ⟨fun _ _ _ => rfl, fun h n hn => (h n hn).symm,
    fun h h' n hn => (h n hn).trans (h' n hn)⟩

/-- **The isomorphisms on the instances are the core's isomorphisms up to agreement on the
instances**, when the links of both interactions join instances: restriction is a bijection from
the classes of agreement. -/
def quotientEquiv (hδ : LinksAtInstances δ) (hδ' : LinksAtInstances δ') :
    Quotient (agreement δ δ') ≃ InstanceIso δ δ' where
  toFun := Quotient.lift ofIso fun _ _ h => ofIso_eq_ofIso_iff.2 h
  invFun f := Quotient.mk _ (f.toIso hδ hδ')
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h e =>
      refine Quotient.sound fun n hn => ?_
      rw [toIso_toFun_of_lt _ hδ hδ' hn]
      rfl
  right_inv f := ofIso_toIso f hδ hδ'

theorem quotientEquiv_mk (hδ : LinksAtInstances δ) (hδ' : LinksAtInstances δ')
    (e : TranscendentalSyntax.Interaction.Iso δ δ') :
    quotientEquiv hδ hδ' (Quotient.mk _ e) = ofIso e :=
  rfl

end InstanceIso

/-- **The core's isomorphisms do not form a groupoid.** Their maps are constrained only on the
instances, so the interaction with no instance and no link has an isomorphism, with both maps
constantly `0`, that no isomorphism undoes. -/
theorem exists_iso_trans_ne_refl (ι : Type*) :
    ∃ (δ : TranscendentalSyntax.Interaction ι) (e : TranscendentalSyntax.Interaction.Iso δ δ),
      ∀ e' : TranscendentalSyntax.Interaction.Iso δ δ,
        e.trans e' ≠ TranscendentalSyntax.Interaction.Iso.refl δ := by
  let δ : TranscendentalSyntax.Interaction ι := ⟨[], []⟩
  let e : TranscendentalSyntax.Interaction.Iso δ δ :=
    { toFun := fun _ => 0
      invFun := fun _ => 0
      toFun_lt := fun _ hn => absurd hn (Nat.not_lt_zero _)
      invFun_lt := fun _ hn => absurd hn (Nat.not_lt_zero _)
      left_inv := fun _ hn => absurd hn (Nat.not_lt_zero _)
      right_inv := fun _ hn => absurd hn (Nat.not_lt_zero _)
      label := fun _ hn => absurd hn (Nat.not_lt_zero _)
      links_fwd := fun _ hl => absurd hl List.not_mem_nil
      links_bwd := fun _ hl => absurd hl List.not_mem_nil }
  refine ⟨δ, e, fun e' he => ?_⟩
  have h₀ := congrArg (fun e'' => TranscendentalSyntax.Interaction.Iso.toFun e'' 0) he
  have h₁ := congrArg (fun e'' => TranscendentalSyntax.Interaction.Iso.toFun e'' 1) he
  simp only [TranscendentalSyntax.Interaction.Iso.trans, TranscendentalSyntax.Interaction.Iso.refl,
    Function.comp_apply, id_eq, e] at h₀ h₁
  omega

/-! ## The package's groupoid -/

namespace Interaction.Iso

variable {P : Family k Symbol I} {A : Set Symbol} {Γ Γ' Γ'' Γ''' : Contraction.Interaction P A}

theorem trans_assoc (f : Contraction.Interaction.Iso Γ Γ') (g : Contraction.Interaction.Iso Γ' Γ'')
    (h : Contraction.Interaction.Iso Γ'' Γ''') : (f.trans g).trans h = f.trans (g.trans h) :=
  ext rfl

theorem refl_trans (f : Contraction.Interaction.Iso Γ Γ') : (refl Γ).trans f = f :=
  ext rfl

theorem trans_refl (f : Contraction.Interaction.Iso Γ Γ') : f.trans (refl Γ') = f :=
  ext rfl

theorem trans_symm (f : Contraction.Interaction.Iso Γ Γ') : f.trans f.symm = refl Γ :=
  ext (Equiv.self_trans_symm f.toEquiv)

theorem symm_trans (f : Contraction.Interaction.Iso Γ Γ') : f.symm.trans f = refl Γ' :=
  ext (Equiv.symm_trans_self f.toEquiv)

/-- The automorphisms of an interaction form a group under composition: `f * g` is `g` followed by
`f`, as for `InstanceIso.instGroup`. -/
instance instGroup : Group (Contraction.Interaction.Iso Γ Γ) where
  mul f g := g.trans f
  one := refl Γ
  inv := symm
  mul_assoc f g h := (trans_assoc h g f).symm
  one_mul := trans_refl
  mul_one := refl_trans
  inv_mul_cancel := trans_symm

theorem mul_toEquiv (f g : Contraction.Interaction.Iso Γ Γ) :
    (f * g).toEquiv = g.toEquiv.trans f.toEquiv :=
  rfl

theorem one_toEquiv : (1 : Contraction.Interaction.Iso Γ Γ).toEquiv = Equiv.refl _ :=
  rfl

theorem inv_toEquiv (f : Contraction.Interaction.Iso Γ Γ) : f⁻¹.toEquiv = f.toEquiv.symm :=
  rfl

end Interaction.Iso

/-! ## The translation is a functor, both ways -/

namespace Interaction

variable [DecidableEq I] {P : Family k Symbol I} {A : Set Symbol}

section OfSequence

variable {δ δ' δ'' : TranscendentalSyntax.Interaction I}
  (h : LinksMatch P.clause (· ∈ A) δ) (h' : LinksMatch P.clause (· ∈ A) δ')
  (h'' : LinksMatch P.clause (· ∈ A) δ'')

/-- **Identities.** The translation of the identity is the identity. -/
theorem isoOfInstanceIso_refl :
    isoOfInstanceIso h h (InstanceIso.refl δ) = Contraction.Interaction.Iso.refl (ofSequence δ h) :=
  Contraction.Interaction.Iso.ext (Equiv.ext fun v => (instancesEquiv h).apply_symm_apply v)

/-- **Composites.** The translation of a composite is the composite of the translations. -/
theorem isoOfInstanceIso_trans (f : InstanceIso δ δ') (g : InstanceIso δ' δ'') :
    isoOfInstanceIso h h'' (f.trans g) =
      (isoOfInstanceIso h h' f).trans (isoOfInstanceIso h' h'' g) :=
  Contraction.Interaction.Iso.ext (Equiv.ext fun v => by
    show instancesEquiv h'' (g.toEquiv (f.toEquiv ((instancesEquiv h).symm v))) =
      instancesEquiv h'' (g.toEquiv ((instancesEquiv h').symm
        (instancesEquiv h' (f.toEquiv ((instancesEquiv h).symm v)))))
    rw [Equiv.symm_apply_apply])

/-- **Inverses.** The translation of the inverse is the inverse of the translation. -/
theorem isoOfInstanceIso_symm (f : InstanceIso δ δ') :
    isoOfInstanceIso h' h f.symm = (isoOfInstanceIso h h' f).symm :=
  Contraction.Interaction.Iso.ext (Equiv.ext fun _ => rfl)

theorem instanceIsoOfIso_refl :
    instanceIsoOfIso h h (Contraction.Interaction.Iso.refl (ofSequence δ h)) = InstanceIso.refl δ :=
  InstanceIso.ext (Equiv.ext fun t => (instancesEquiv h).symm_apply_apply t)

theorem instanceIsoOfIso_trans
    (g : Contraction.Interaction.Iso (ofSequence δ h) (ofSequence δ' h'))
    (g' : Contraction.Interaction.Iso (ofSequence δ' h') (ofSequence δ'' h'')) :
    instanceIsoOfIso h h'' (g.trans g') =
      (instanceIsoOfIso h h' g).trans (instanceIsoOfIso h' h'' g') :=
  InstanceIso.ext (Equiv.ext fun t => by
    show (instancesEquiv h'').symm (g'.toEquiv (g.toEquiv (instancesEquiv h t))) =
      (instancesEquiv h'').symm (g'.toEquiv (instancesEquiv h' ((instancesEquiv h').symm
        (g.toEquiv (instancesEquiv h t)))))
    rw [Equiv.apply_symm_apply])

/-- **The automorphism groups.** The isomorphisms on the instances of `δ` with itself and the
automorphisms of its translation form isomorphic groups. -/
noncomputable def autMulEquiv :
    InstanceIso δ δ ≃* Contraction.Interaction.Iso (ofSequence δ h) (ofSequence δ h) where
  toEquiv := isoEquiv h h
  map_mul' f g := isoOfInstanceIso_trans h h h g f

theorem autMulEquiv_apply (f : InstanceIso δ δ) : autMulEquiv h f = isoOfInstanceIso h h f :=
  rfl

end OfSequence

section ToSequence

variable {Γ Γ' Γ'' Δ Δ' Δ'' : Contraction.Interaction P A}

omit [DecidableEq I] in
theorem isoCongr_refl (f : Contraction.Interaction.Iso Γ Δ) :
    isoCongr f f (Contraction.Interaction.Iso.refl Γ) = Contraction.Interaction.Iso.refl Δ :=
  Contraction.Interaction.Iso.ext (Equiv.ext fun v => f.toEquiv.apply_symm_apply v)

omit [DecidableEq I] in
theorem isoCongr_trans (f : Contraction.Interaction.Iso Γ Δ)
    (f' : Contraction.Interaction.Iso Γ' Δ')
    (f'' : Contraction.Interaction.Iso Γ'' Δ'') (g : Contraction.Interaction.Iso Γ Γ')
    (g' : Contraction.Interaction.Iso Γ' Γ'') :
    isoCongr f f'' (g.trans g') = (isoCongr f f' g).trans (isoCongr f' f'' g') :=
  Contraction.Interaction.Iso.ext (Equiv.ext fun v => by
    show f''.toEquiv (g'.toEquiv (g.toEquiv (f.toEquiv.symm v))) =
      f''.toEquiv (g'.toEquiv (f'.toEquiv.symm (f'.toEquiv (g.toEquiv (f.toEquiv.symm v)))))
    rw [Equiv.symm_apply_apply])

omit [DecidableEq I] in
theorem trans_isoCongr (f : Contraction.Interaction.Iso Γ Δ)
    (f' : Contraction.Interaction.Iso Γ' Δ') (g : Contraction.Interaction.Iso Γ Γ') :
    f.trans (isoCongr f f' g) = g.trans f' :=
  Contraction.Interaction.Iso.ext (Equiv.ext fun v => by
    show f'.toEquiv (g.toEquiv (f.toEquiv.symm (f.toEquiv v))) = f'.toEquiv (g.toEquiv v)
    rw [Equiv.symm_apply_apply])

omit [DecidableEq I] in
theorem isoCongr_trans_symm (f : Contraction.Interaction.Iso Γ Δ)
    (f' : Contraction.Interaction.Iso Γ' Δ') (g : Contraction.Interaction.Iso Γ Γ') :
    (isoCongr f f' g).trans f'.symm = f.symm.trans g :=
  Contraction.Interaction.Iso.ext (Equiv.ext fun v => by
    show f'.toEquiv.symm (f'.toEquiv (g.toEquiv (f.toEquiv.symm v))) = g.toEquiv (f.toEquiv.symm v)
    rw [Equiv.symm_apply_apply])

theorem isoEquivToSequence_apply (g : Contraction.Interaction.Iso Γ Γ') :
    isoEquivToSequence g = instanceIsoOfIso (linksMatch_toSequence Γ) (linksMatch_toSequence Γ')
      (isoCongr (isoOfSequence Γ) (isoOfSequence Γ') g) :=
  rfl

/-- **Identities**, from sets to sequences. -/
theorem isoEquivToSequence_refl (Γ : Contraction.Interaction P A) :
    isoEquivToSequence (Contraction.Interaction.Iso.refl Γ) = InstanceIso.refl (toSequence Γ) := by
  rw [isoEquivToSequence_apply, isoCongr_refl, instanceIsoOfIso_refl]

/-- **Composites**, from sets to sequences. -/
theorem isoEquivToSequence_trans (g : Contraction.Interaction.Iso Γ Γ')
    (g' : Contraction.Interaction.Iso Γ' Γ'') :
    isoEquivToSequence (g.trans g') = (isoEquivToSequence g).trans (isoEquivToSequence g') := by
  rw [isoEquivToSequence_apply, isoEquivToSequence_apply, isoEquivToSequence_apply,
    isoCongr_trans _ (isoOfSequence Γ'), instanceIsoOfIso_trans]

/-- **The automorphism groups**, from sets to sequences. -/
noncomputable def autMulEquivToSequence (Γ : Contraction.Interaction P A) :
    Contraction.Interaction.Iso Γ Γ ≃* InstanceIso (toSequence Γ) (toSequence Γ) where
  toEquiv := isoEquivToSequence
  map_mul' g g' := isoEquivToSequence_trans g' g

/-- **Essential surjectivity.** Every interaction is isomorphic to the translation of an
interaction of the core whose links match literals on `A`: that of its sequence. -/
theorem exists_iso_ofSequence (Γ : Contraction.Interaction P A) :
    ∃ δ : TranscendentalSyntax.Interaction I, ∃ h : LinksMatch P.clause (· ∈ A) δ,
      Nonempty (Contraction.Interaction.Iso (ofSequence δ h) Γ) :=
  ⟨toSequence Γ, linksMatch_toSequence Γ, ⟨(isoOfSequence Γ).symm⟩⟩

end ToSequence

end Interaction

/-! ## The equivalence, in Mathlib's terms -/

section Groupoids

open CategoryTheory

/-- **The core's groupoid**: the core's interactions, with the isomorphisms on the instances. -/
instance InstanceIso.groupoid {ι : Type*} : Groupoid (TranscendentalSyntax.Interaction ι) where
  Hom := InstanceIso
  id := InstanceIso.refl
  comp f g := f.trans g
  id_comp := InstanceIso.refl_trans
  comp_id := InstanceIso.trans_refl
  assoc := InstanceIso.trans_assoc
  inv f := f.symm
  inv_comp := InstanceIso.symm_trans
  comp_inv := InstanceIso.trans_symm

/-- **The package's groupoid**: the interactions of `P` on `A`, with their isomorphisms. -/
instance Interaction.Iso.groupoid {P : Family k Symbol I} {A : Set Symbol} :
    Groupoid (Contraction.Interaction P A) where
  Hom := Contraction.Interaction.Iso
  id := Contraction.Interaction.Iso.refl
  comp f g := f.trans g
  id_comp := Contraction.Interaction.Iso.refl_trans
  comp_id := Contraction.Interaction.Iso.trans_refl
  assoc := Contraction.Interaction.Iso.trans_assoc
  inv f := f.symm
  inv_comp := Contraction.Interaction.Iso.symm_trans
  comp_inv := Contraction.Interaction.Iso.trans_symm

variable (P : Family k Symbol I) (A : Set Symbol)

/-- The core's side of the equivalence: the full subgroupoid of the core's interactions whose links
match literals on `A`. -/
abbrev SequenceInteraction : Type v :=
  ObjectProperty.FullSubcategory (C := TranscendentalSyntax.Interaction I)
    (LinksMatch P.clause (· ∈ A))

/-- The core's side is a groupoid: a full subcategory of a groupoid. -/
instance SequenceInteraction.isGroupoid : IsGroupoid (SequenceInteraction P A) :=
  isGroupoid_of_reflects_iso (ObjectProperty.ι _)

namespace Interaction

variable [DecidableEq I]

/-- **The translation as a functor**: `ofSequence` on objects, `isoOfInstanceIso` on morphisms. -/
@[simps]
noncomputable def ofSequenceFunctor : SequenceInteraction P A ⥤ Contraction.Interaction P A where
  obj X := ofSequence X.obj X.property
  map f := isoOfInstanceIso _ _ f.hom
  map_id X := isoOfInstanceIso_refl X.property
  map_comp f g := isoOfInstanceIso_trans _ _ _ f.hom g.hom

/-- **The translation is fully faithful**, by the bridge's `isoEquiv`. -/
noncomputable def ofSequenceFullyFaithful : (ofSequenceFunctor P A).FullyFaithful where
  preimage {X Y} g := ObjectProperty.homMk ((isoEquiv X.property Y.property).symm g)
  map_preimage {X Y} g := (isoEquiv X.property Y.property).apply_symm_apply g
  preimage_map {X Y} f :=
    ObjectProperty.hom_ext _ ((isoEquiv X.property Y.property).symm_apply_apply f.hom)

instance ofSequenceFunctor_full : (ofSequenceFunctor P A).Full :=
  (ofSequenceFullyFaithful P A).full

instance ofSequenceFunctor_faithful : (ofSequenceFunctor P A).Faithful :=
  (ofSequenceFullyFaithful P A).faithful

/-- **The translation is essentially surjective**, by the bridge's `isoOfSequence`. -/
instance ofSequenceFunctor_essSurj : (ofSequenceFunctor P A).EssSurj where
  mem_essImage Γ := ⟨⟨toSequence Γ, linksMatch_toSequence Γ⟩,
    ⟨(Groupoid.isoEquivHom _ _).symm (isoOfSequence Γ).symm⟩⟩

/-- **The translation is an equivalence of groupoids.** -/
instance ofSequenceFunctor_isEquivalence : (ofSequenceFunctor P A).IsEquivalence where

/-- **The inverse functor**: `toSequence` on objects, `isoEquivToSequence` on morphisms. -/
@[simps]
noncomputable def toSequenceFunctor : Contraction.Interaction P A ⥤ SequenceInteraction P A where
  obj Γ := ⟨toSequence Γ, linksMatch_toSequence Γ⟩
  map g := ObjectProperty.homMk (isoEquivToSequence g)
  map_id Γ := ObjectProperty.hom_ext _ (isoEquivToSequence_refl Γ)
  map_comp g g' := ObjectProperty.hom_ext _ (isoEquivToSequence_trans g g')

theorem ofSequenceFunctor_map_toSequenceFunctor_map {Γ Γ' : Contraction.Interaction P A}
    (g : Γ ⟶ Γ') :
    (ofSequenceFunctor P A).map ((toSequenceFunctor P A).map g) =
      isoCongr (isoOfSequence Γ) (isoOfSequence Γ') g :=
  (isoEquiv _ _).apply_symm_apply _

/-- The unit at `X`: the isomorphism on the instances from `X.obj` to the sequence of its
translation whose translation is `isoOfSequence`. -/
noncomputable def sequenceUnit (X : SequenceInteraction P A) :
    InstanceIso X.obj (toSequence (ofSequence X.obj X.property)) :=
  (isoEquiv X.property (linksMatch_toSequence _)).symm (isoOfSequence (ofSequence X.obj X.property))

theorem isoOfInstanceIso_sequenceUnit (X : SequenceInteraction P A) :
    isoOfInstanceIso X.property (linksMatch_toSequence _) (sequenceUnit P A X) =
      isoOfSequence (ofSequence X.obj X.property) :=
  (isoEquiv _ _).apply_symm_apply _

/-- **The unit** of the equivalence, given by `sequenceUnit`. -/
noncomputable def sequenceUnitIso :
    𝟭 (SequenceInteraction P A) ≅ ofSequenceFunctor P A ⋙ toSequenceFunctor P A :=
  NatIso.ofComponents
    (fun X => ObjectProperty.isoMk _ ((Groupoid.isoEquivHom _ _).symm (sequenceUnit P A X)))
    (fun {X Y} f => (ofSequenceFunctor P A).map_injective (by
      rw [Functor.map_comp, Functor.map_comp, Functor.id_map, Functor.comp_map,
        ofSequenceFunctor_map_toSequenceFunctor_map]
      change ((ofSequenceFunctor P A).map f).trans
          (isoOfInstanceIso Y.property (linksMatch_toSequence _) (sequenceUnit P A Y)) =
        (isoOfInstanceIso X.property (linksMatch_toSequence _) (sequenceUnit P A X)).trans
          (isoCongr (isoOfSequence _) (isoOfSequence _) ((ofSequenceFunctor P A).map f))
      rw [isoOfInstanceIso_sequenceUnit, isoOfInstanceIso_sequenceUnit]
      exact (trans_isoCongr _ _ _).symm))

/-- **The counit** of the equivalence: the inverse of `isoOfSequence`. -/
noncomputable def sequenceCounitIso :
    toSequenceFunctor P A ⋙ ofSequenceFunctor P A ≅ 𝟭 (Contraction.Interaction P A) :=
  NatIso.ofComponents (fun Γ => (Groupoid.isoEquivHom _ _).symm (isoOfSequence Γ).symm)
    (fun {Γ Γ'} g => by
      rw [Functor.id_map, Functor.comp_map, ofSequenceFunctor_map_toSequenceFunctor_map]
      exact isoCongr_trans_symm (isoOfSequence Γ) (isoOfSequence Γ') g)

/-- **The equivalence of groupoids**, with `ofSequenceFunctor` and its inverse
`toSequenceFunctor`. -/
noncomputable def sequenceEquivalence : SequenceInteraction P A ≌ Contraction.Interaction P A :=
  CategoryTheory.Equivalence.mk (ofSequenceFunctor P A) (toSequenceFunctor P A)
    (sequenceUnitIso P A) (sequenceCounitIso P A)

theorem sequenceEquivalence_functor : (sequenceEquivalence P A).functor = ofSequenceFunctor P A :=
  rfl

theorem sequenceEquivalence_inverse : (sequenceEquivalence P A).inverse = toSequenceFunctor P A :=
  rfl

theorem sequenceEquivalence_counitIso :
    (sequenceEquivalence P A).counitIso = sequenceCounitIso P A :=
  rfl

/-! ### The quantities -/

variable {P A}

/-- **Acceptance**: under closure, by the bridge's `accepted_iff_ofSequence`. -/
theorem accepted_iff_ofSequenceFunctor (X : SequenceInteraction P A) :
    X.obj.Accepted P.clause (· ∈ A) .closed ↔ ((ofSequenceFunctor P A).obj X).Connected ∧
      ((ofSequenceFunctor P A).obj X).Solvable ∧ ((ofSequenceFunctor P A).obj X).Closed :=
  accepted_iff_ofSequence X.property

/-- **The residual** of a solvable interaction is its resolvent, by the bridge's
`residual_ofSequence`. -/
theorem residual_ofSequenceFunctor [DecidableEq Symbol] (X : SequenceInteraction P A)
    (hs : X.obj.Solvable P.clause) :
    ((ofSequenceFunctor P A).obj X).residual = Configuration.mk (X.obj.resolvent P.clause) :=
  residual_ofSequence X.property hs

/-- **The degree**, by the bridge's `degree_ofSequence`. -/
theorem degree_ofSequenceFunctor (X : SequenceInteraction P A) :
    ((ofSequenceFunctor P A).obj X).degree = (X.obj.instances.map P.degree).sum :=
  degree_ofSequence X.property

/-- **The weight**, by the bridge's `weight_ofSequence`. -/
theorem weight_ofSequenceFunctor [CommMonoid k] (X : SequenceInteraction P A) :
    ((ofSequenceFunctor P A).obj X).weight = (X.obj.instances.map P.weight).prod :=
  weight_ofSequence X.property

/-- **The number of automorphisms**, by the bridge's `autCard_ofSequence`; `autMulEquiv`
gives the groups. -/
theorem autCard_ofSequenceFunctor (X : SequenceInteraction P A) :
    ((ofSequenceFunctor P A).obj X).autCard = InstanceIso.autCard X.obj :=
  autCard_ofSequence X.property

/-! ### Accepted interactions -/

variable (P A)

/-- The interactions that Definition 6.3 counts: connected, solvable and closed. -/
def acceptedOn : ObjectProperty (Contraction.Interaction P A) :=
  fun Γ => Γ.Connected ∧ Γ.Solvable ∧ Γ.Closed

/-- The objects of the core's side accepted under closure. -/
def sequenceAcceptedOn : ObjectProperty (SequenceInteraction P A) :=
  fun X => X.obj.Accepted P.clause (· ∈ A) .closed

instance acceptedOn_isClosedUnderIsomorphisms : (acceptedOn P A).IsClosedUnderIsomorphisms where
  of_iso e hΓ := ⟨(Contraction.Interaction.Iso.connected_iff e.hom).2 hΓ.1,
    (Contraction.Interaction.Iso.solvable_iff e.hom).2 hΓ.2.1,
    (Contraction.Interaction.Iso.closed_iff e.hom).2 hΓ.2.2⟩

theorem acceptedOn_inverseImage :
    (acceptedOn P A).inverseImage (sequenceEquivalence P A).functor = sequenceAcceptedOn P A :=
  funext fun X => propext (accepted_iff_ofSequenceFunctor X).symm

/-- **The equivalence restricts to accepted interactions**: those of the core accepted under
closure, and the connected, solvable, closed interactions of the package. -/
noncomputable def acceptedEquivalence :
    (sequenceAcceptedOn P A).FullSubcategory ≌ (acceptedOn P A).FullSubcategory :=
  (sequenceEquivalence P A).congrFullSubcategory (acceptedOn_inverseImage P A)

end Interaction

end Groupoids

end Contraction
