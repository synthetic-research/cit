# One type of interactions, stage 1: the two groupoids are equivalent

Step 4 of the placement plan (Section 9, "One type of interactions"), approved by the owner on
2026-12-16. Stage 1 is mathematical: the package's interactions and the core's interactions form
equivalent groupoids, and the equivalence keeps acceptance, residuals, degrees, weights and
automorphism groups. Nothing is deleted or retired.

Worktree: `/root/research-worktrees/transcendental-syntax/interactions-unify`, branch
`step4/interactions`, from `origin/main` at d26d58cd. New module:
`transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/Lists/Translation/Groupoids.lean`.

Throughout, `P : Family k Symbol I` is a family (Definition 6.1 of the contraction paper),
`A : Set Symbol`, and `[DecidableEq I]` wherever the translation is used (`ofSequence` needs it).

## 1. The two groupoids

### 1.1 The core's groupoid

- **Objects.** The core's interactions `δ : TranscendentalSyntax.Interaction I`: a list
  `instances : List I` and a list `links : List Link`, a link being a pair of occurrences
  `⟨instance number, position⟩`.
- **Morphisms.** `InstanceIso δ δ'` (`Lists/Execution/Weighted/Automorphisms.lean`): a bijection
  `toEquiv : Fin δ.instances.length ≃ Fin δ'.instances.length` that keeps the index of each
  instance (`index_eq`) and carries linked pairs of occurrences onto linked pairs, in both
  directions (`linked_iff`).
- **Composition, identities, inverses.** `InstanceIso.trans` (first `f`, then `g`),
  `InstanceIso.refl`, `InstanceIso.symm`, all `@[simps]`. Equality is equality of the bijections
  (`InstanceIso.ext`). So the groupoid laws are those of `Equiv`: associativity and the unit laws
  hold on the nose, and `f.trans f.symm = refl`, `f.symm.trans f = refl` follow from
  `Equiv.self_trans_symm` and `Equiv.symm_trans_self`. **`InstanceIso` already composes**; the
  file has the automorphism group (`InstanceIso.instGroup`, `f * g = g.trans f`) and conjugation
  (`InstanceIso.conj`, a `≃*`), but no lemma states the groupoid laws between different objects.
  The new module states them and makes the groupoid an instance on all core interactions.
- **The objects of the equivalence** are the full subgroupoid on the interactions whose links
  match literals on `A` (`LinksMatch P.clause (· ∈ A)`, `Lists/Translation/Occurrences.lean`):
  every link joins a positive and a negative literal of one symbol in `A`, and the links are
  disjoint. Admissible interactions satisfy it (`linksMatch_of_admissible`), it is the domain of
  `ofSequence`, and on such interactions (indeed whenever the links join instances,
  `LinksAtInstances`) the isomorphisms on the instances are the first paper's isomorphisms
  (`isomorphic_iff_nonempty_instanceIso`).

**Why not the core's `Interaction.Iso`.** It stores two maps `ℕ → ℕ`, constrained only below the
numbers of instances. `Iso.refl`, `Iso.trans` and `Iso.symm` exist and satisfy associativity and
the unit laws on the nose (composition of functions), so the core's isomorphisms form a category.
But it is not a groupoid: `e.trans e.symm` has the map `e.invFun ∘ e.toFun`, which is the
identity only on the instances. A witness: the interaction with no instance and no link has an
isomorphism `e` whose two maps are constantly `0`, and `e.trans e' ≠ refl` for every `e'`, since
`(e.trans e').toFun 1 = e'.toFun 0 = (e.trans e').toFun 0`. So `Iso δ δ` is an infinite type with
non-invertible elements, never counted. The groupoid is the quotient of the core's category by
agreement on the instances:
- restriction `InstanceIso.ofIso` sends two isomorphisms to the same one exactly when they agree on
  the instances (`ofIso_eq_ofIso_iff`, bridge);
- it is onto when the links of both interactions join instances (`InstanceIso.toIso`,
  `ofIso_toIso`, bridge);
- it keeps identities, composites and inverses (new: `ofIso_refl`, `ofIso_trans`, `ofIso_symm`).
So `InstanceIso δ δ'` is `Iso δ δ'` up to agreement on the instances (new: the quotient
equivalence `InstanceIso.quotientEquiv`), and the groupoid is that quotient category.

### 1.2 The package's groupoid

- **Objects.** `Contraction.Interaction P A` (`Lists/Families/Interaction.lean`): a finite set of
  instances `(i, j) : I × ℕ`, a finite set of links between their occurrences, a matching on `A`
  of the items of the family (`isMatching`), and links at instances (`mem_instances`).
- **Morphisms.** `Contraction.Interaction.Iso Γ Γ'`: a bijection `toEquiv : Γ.instances ≃
  Γ'.instances` that keeps indices (`index_eq`) and carries links onto links (`links_iff`).
- **Composition, identities, inverses.** `Iso.trans`, `Iso.refl`, `Iso.symm`; equality is equality
  of the bijections (`Iso.ext`). The laws again are those of `Equiv`.
- **No group yet.** `Iso Γ Γ` has a `Finite` instance and a conjugation `Iso.conj` (an `Equiv`),
  but no group structure. New: `Iso.instGroup`, with the convention of `InstanceIso.instGroup`
  (`f * g = g.trans f`), which is also Mathlib's convention for `Aut`.

## 2. The functor

`F = ofSequenceFunctor P A`, from the full subgroupoid of core interactions whose links match
literals on `A` to the package's groupoid:

- **on objects** `F ⟨δ, h⟩ = Interaction.ofSequence δ h` (bridge): the instances `(iₙ, n)` for the
  instances `i₀, i₁, …` of `δ`, and the links of `δ`, each written with its positive end first
  (`Family.linksOf`);
- **on morphisms** `F f = Interaction.isoOfInstanceIso h h' f` (bridge): the bijection
  `(instancesEquiv h).symm.trans (f.toEquiv.trans (instancesEquiv h'))`, where
  `instancesEquiv h : Fin δ.instances.length ≃ (ofSequence δ h).instances` is `t ↦ (iₜ, t)`.

**Functoriality** is new: `isoOfInstanceIso h h (InstanceIso.refl δ) = Iso.refl _` and
`isoOfInstanceIso h h'' (f.trans g) = (isoOfInstanceIso h h' f).trans (isoOfInstanceIso h' h'' g)`,
since `instancesEquiv h'` cancels against its inverse in the middle. Inverses follow
(`isoOfInstanceIso_symm`).

**Fully faithful** (bridge): `Interaction.isoEquiv h h'` is a bijection
`InstanceIso δ δ' ≃ Iso (ofSequence δ h) (ofSequence δ' h')` whose forward map is
`isoOfInstanceIso`. With functoriality this is a fully faithful functor (new:
`ofSequenceFullyFaithful`, a `Functor.FullyFaithful`, with its `Full` and `Faithful` instances).

**Essentially surjective** (bridge): `Interaction.isoOfSequence Γ :
Iso Γ (ofSequence (toSequence Γ) (linksMatch_toSequence Γ))` for every `Γ`.

## 3. The inverse direction

`G = toSequenceFunctor P A`:

- **on objects** `G Γ = ⟨Interaction.toSequence Γ, linksMatch_toSequence Γ⟩` (bridge): the
  instances of `Γ`, numbered by a fixed enumeration (`Interaction.number`), with its links;
- **on morphisms** `G g = Interaction.isoEquivToSequence g` (bridge), which is
  `isoCongr (isoOfSequence Γ) (isoOfSequence Γ')` followed by `(isoEquiv _ _).symm`.

Functoriality of `G` is new (`isoEquivToSequence_refl`, `isoEquivToSequence_trans`): `isoCongr`
keeps composites because `isoOfSequence Γ'` cancels against its inverse, and `(isoEquiv _ _).symm`
keeps them because `isoEquiv` does.

- **Counit** `ε_Γ = (isoOfSequence Γ).symm : F (G Γ) ⟶ Γ`.
- **Unit** `η_X = (isoEquiv h _).symm (isoOfSequence (ofSequence δ h)) : X ⟶ G (F X)` for
  `X = ⟨δ, h⟩`.
- Both are natural (new); the check is in the package's groupoid, after applying the faithful `F`.
  `F (G g) = isoCongr … g = (isoOfSequence Γ).symm ≫ g ≫ isoOfSequence Γ'`, so
  `F (G g) ≫ ε_Γ' = ε_Γ ≫ g`, and similarly for `η`.

Then `sequenceEquivalence P A := Equivalence.mk F G η ε` (Mathlib adjointifies `η`), whose
functor is `F` and whose inverse is `G`.

## 4. The statements to prove

All in `Lists/Translation/Groupoids.lean`, namespace `Contraction`. Names are provisional until
written; the report gives the final ones with their types.

**Groupoid laws and groups.**
1. `InstanceIso.trans_assoc`, `InstanceIso.refl_trans`, `InstanceIso.trans_refl`,
   `InstanceIso.trans_symm`, `InstanceIso.symm_trans`.
2. The same five for `Contraction.Interaction.Iso`.
3. `Interaction.Iso.instGroup : Group (Contraction.Interaction.Iso Γ Γ)`, with
   `mul_toEquiv`, `one_toEquiv`, `inv_toEquiv`.

**The core's isomorphisms.**
4. `InstanceIso.ofIso_refl`, `InstanceIso.ofIso_trans`, `InstanceIso.ofIso_symm`.
5. The setoid of agreement on the instances, and
   `InstanceIso.quotientEquiv (hδ : LinksAtInstances δ) (hδ' : LinksAtInstances δ') :
   Quotient (agreement δ δ') ≃ InstanceIso δ δ'`.
6. The witness that the core's isomorphisms do not form a groupoid:
   `∃ (δ : TranscendentalSyntax.Interaction I) (e : TranscendentalSyntax.Interaction.Iso δ δ),
   ∀ e', e.trans e' ≠ TranscendentalSyntax.Interaction.Iso.refl δ`.

**The translation is a functor, both ways.**
7. `Interaction.isoOfInstanceIso_refl`, `Interaction.isoOfInstanceIso_trans`,
   `Interaction.isoOfInstanceIso_symm`.
8. `Interaction.isoEquivToSequence_refl`, `Interaction.isoEquivToSequence_trans`.

**Automorphism groups.**
9. `Interaction.autMulEquiv (h : LinksMatch P.clause (· ∈ A) δ) :
   InstanceIso δ δ ≃* Contraction.Interaction.Iso (ofSequence δ h) (ofSequence δ h)`, whose
   underlying bijection is `isoEquiv h h`.
10. `Interaction.autMulEquivToSequence (Γ) :
    Contraction.Interaction.Iso Γ Γ ≃* InstanceIso (toSequence Γ) (toSequence Γ)`.

**Essential surjectivity, explicitly.**
11. `Interaction.exists_iso_ofSequence (Γ) :
    ∃ δ, ∃ h : LinksMatch P.clause (· ∈ A) δ, Nonempty (Contraction.Interaction.Iso (ofSequence δ h) Γ)`.

**Mathlib's packaging.**
12. `instance : Groupoid (TranscendentalSyntax.Interaction I)` with `X ⟶ Y := InstanceIso X Y`,
    and `instance : Groupoid (Contraction.Interaction P A)` with `X ⟶ Y := Iso X Y`.
13. `ofSequenceFunctor P A : (LinksMatch P.clause (· ∈ A)).FullSubcategory ⥤
    Contraction.Interaction P A` (the property is an `ObjectProperty` of the core's groupoid as it
    stands).
14. `ofSequenceFullyFaithful P A : (ofSequenceFunctor P A).FullyFaithful`; instances `Full`,
    `Faithful`, `EssSurj`, `IsEquivalence`.
15. `toSequenceFunctor P A`, and `sequenceEquivalence P A :
    (LinksMatch P.clause (· ∈ A)).FullSubcategory ≌ Contraction.Interaction P A` with
    `functor = ofSequenceFunctor P A` and `inverse = toSequenceFunctor P A`.
16. The quantities, for `X` in the subgroupoid and `F = ofSequenceFunctor P A` (one-line
    restatements of the bridge's lemmas, cited):
    - acceptance: `X.obj.Accepted P.clause (· ∈ A) .closed ↔ (F.obj X).Connected ∧
      (F.obj X).Solvable ∧ (F.obj X).Closed` (`accepted_iff_ofSequence`; also
      `connected_ofSequence_iff`, `solvable_ofSequence_iff`, `closed_ofSequence_iff`);
    - residual, for solvable `X.obj`: `(F.obj X).residual = Configuration.mk (X.obj.resolvent
      P.clause)` (`residual_ofSequence`);
    - degree and weight: `(F.obj X).degree = (X.obj.instances.map P.degree).sum` and
      `(F.obj X).weight = (X.obj.instances.map P.weight).prod` (`degree_ofSequence`,
      `weight_ofSequence`);
    - number of automorphisms: `(F.obj X).autCard = InstanceIso.autCard X.obj`
      (`autCard_ofSequence`), refined by 9 to the groups.
17. Acceptance is closed under isomorphisms in the package (`Iso.connected_iff`,
    `Iso.solvable_iff`, `Iso.closed_iff`), so the equivalence restricts to the accepted ones:
    `acceptedEquivalence P A`, from the accepted objects of the core's subgroupoid to the
    connected, solvable, closed interactions, by Mathlib's `Equivalence.congrFullSubcategory`.
    Its classes are those of `executionEquiv` (bridge); the equivalence adds the morphisms.

If Mathlib's category theory had made trouble with universes or instances, items 12 to 17 would
have been replaced by the explicit items 1 to 11. Expected universes: the core's objects are in
`Type v` (with `I : Type v`) and its morphisms in `Type`; the package's objects and morphisms are in
`Type v`. Mathlib's functors and equivalences allow different morphism universes on the two sides.
The core cannot import Mathlib, so the core's groupoid instance is declared in the package.

## 5. What the bridge already proves, and what is new

Already proved by the bridge (cited, not reproved):
- the translation on objects both ways (`ofSequence`, `toSequence`, `linksMatch_toSequence`);
- the bijections of isomorphisms (`isoEquiv`, `isoEquivToSequence`, `isoCongr`) and the round
  trips (`isoOfSequence`, `isomorphic_toSequence_ofSequence`);
- isomorphism, counted: `isomorphic_iff_ofSequence`, `autCard_ofSequence`, `autCard_toSequence`;
- acceptance, residual, degree, weight, both ways (`accepted_iff_ofSequence`,
  `residual_ofSequence`, `degree_ofSequence`, `weight_ofSequence`, `accepted_toSequence_iff`,
  `resolvent_toSequence`, `degree_toSequence`, `weight_toSequence`) and their invariance under the
  package's isomorphisms (`Iso.connected_iff`, `Iso.solvable_iff`, `Iso.closed_iff`,
  `Iso.residual_eq_of_solvable`, `Iso.degree_eq`, `Iso.weight_eq`, `Iso.autCard_eq`);
- the core's isomorphisms against `InstanceIso` (`ofIso`, `toIso`, `ofIso_eq_ofIso_iff`,
  `ofIso_toIso`, `isomorphic_iff_nonempty_instanceIso`);
- the classes of execution (`executionEquiv`): a bijection of isomorphism classes only.

New:
- the groupoid laws on both sides, the group of the package's automorphisms, and the groupoid
  instances;
- that the bijections of isomorphisms respect identities, composites and inverses, both ways, so
  that the translation is a functor and `toSequence` a functor back;
- the natural unit and counit, and the equivalence itself (fully faithful, essentially
  surjective, `IsEquivalence`, the explicit `Equivalence`);
- the group isomorphisms `≃*` of automorphism groups (the bridge has only their orders);
- the restriction to accepted interactions as an equivalence of groupoids;
- the core's `Interaction.Iso` placed exactly: a category that is not a groupoid (witness), whose
  quotient by agreement on the instances is the groupoid of `InstanceIso`, with restriction
  functorial.

## 6. After the proofs: final names and two departures

Everything in Section 4 is proved under the names given there, with these final names for the
items whose names were provisional:

- 12: `InstanceIso.groupoid` and `Interaction.Iso.groupoid`.
- 13: the core's side is `SequenceInteraction P A`, an abbreviation for
  `ObjectProperty.FullSubcategory (LinksMatch P.clause (· ∈ A))`.
- 14: `ofSequenceFunctor_full`, `ofSequenceFunctor_faithful`, `ofSequenceFunctor_essSurj`,
  `ofSequenceFunctor_isEquivalence`.
- 15: `sequenceUnitIso`, `sequenceCounitIso`, `sequenceEquivalence`, with
  `sequenceEquivalence_functor`, `sequenceEquivalence_inverse` and `sequenceEquivalence_counitIso`
  (all `rfl`). Mathlib's `Equivalence.mk` keeps the counit and adjusts the unit
  (`adjointifyη`), so the unit of `sequenceEquivalence` is the adjusted `sequenceUnitIso`.
- 16: `accepted_iff_ofSequenceFunctor`, `residual_ofSequenceFunctor`, `degree_ofSequenceFunctor`,
  `weight_ofSequenceFunctor`, `autCard_ofSequenceFunctor`.
- 17: `acceptedOn`, `sequenceAcceptedOn`, `acceptedOn_isClosedUnderIsomorphisms`,
  `acceptedOn_inverseImage`, `acceptedEquivalence`.
- Helpers: `isoCongr_refl`, `isoCongr_trans`, `trans_isoCongr`, `isoCongr_trans_symm`,
  `isoEquivToSequence_apply`, `ofSequenceFunctor_map_toSequenceFunctor_map`, `sequenceUnit`,
  `isoOfInstanceIso_sequenceUnit`, `autMulEquiv_apply`, `quotientEquiv_mk`.

Departures:

1. **The core's side is a groupoid by `IsGroupoid`, not by a `Groupoid` instance.** Mathlib gives a
   full subcategory of a groupoid only a `Category` instance. A second `Groupoid` instance would
   be a second route to its category structure, so the module proves
   `SequenceInteraction.isGroupoid : IsGroupoid (SequenceInteraction P A)` instead, by
   `isGroupoid_of_reflects_iso` on the inclusion. The package's side and all of the core's
   interactions have `Groupoid` instances as planned.
2. **The unit is built from an isomorphism on the instances.** `sequenceUnit X` is an
   `InstanceIso X.obj (toSequence (ofSequence X.obj X.property))`, and the unit's component at `X`
   is the isomorphism of the full subcategory that it gives (`ObjectProperty.isoMk`). Naturality
   is checked after applying the faithful functor, as planned.
