import TranscendentalSyntaxMathlib.Lists.Families.Orbits
import TranscendentalSyntaxMathlib.Lists.Translation.Occurrences

/-!
# The two kinds of interactions

The contraction paper at a38b294d, the paragraph after Definition 6.2: "The connected, solvable
interactions are those of the first paper that are admissible on `A` and solvable, with the same
isomorphisms [first paper, Defs 2.6 and 2.7], listed by a set of instances instead of a sequence;
the closed ones are those complete for closure [first paper, Def. 2.8], and the residual is the
resolvent."

Fix a family `P` (Definition 6.1) and symbols `A`. The first paper at f4bcd4dd lists the instances
of an interaction by a sequence of indices of its programme, here the family's lists
`P.clause : I → Clause Symbol`; its interactions are the core library's
`TranscendentalSyntax.Interaction I`, read on the symbols `(· ∈ A)` and with the completion
`Completion.closed`. The interactions of Definition 6.2 are `Contraction.Interaction P A`. This
module translates each kind into the other.

* **From a sequence to a set** (`Interaction.ofSequence`): an interaction `δ` of the first paper
  whose links match literals on `A` (`LinksMatch`; admissible ones do) gives the interaction with
  instances `(iₙ, n)` for the instances `i₀, i₁, …` of `δ` (`indexAt`), and with the links of `δ`,
  each written with its positive end first (`Family.linksOf`). It is
  - connected exactly when `δ` has an instance and every instance is reached from the first
    (`Interaction.connected_ofSequence_iff`);
  - solvable exactly when `δ` is (`Interaction.solvable_ofSequence_iff`), and closed exactly when
    `δ` is complete for closure (`Interaction.closed_ofSequence_iff`);
  - so it is connected and solvable exactly when `δ` is admissible on `A` and solvable
    (`Interaction.connected_solvable_ofSequence_iff`), and connected, solvable and closed exactly
    when `δ` is accepted (`Interaction.accepted_iff_ofSequence`);
  - its residual is the configuration of the resolvent of `δ` (`Interaction.residual_ofSequence`);
  - its multiset of indices is that of `δ` (`Interaction.indices_ofSequence`), so it has the degree
    and the weight of `δ` (`Interaction.degree_ofSequence`, `Interaction.weight_ofSequence`).
  The isomorphisms on the instances of two such interactions (`InstanceIso`, the first paper's
  isomorphisms taken on the instances) are the isomorphisms of their translations
  (`Interaction.isoEquiv`), so two of them are isomorphic in the core exactly when their
  translations are isomorphic (`Interaction.isomorphic_iff_ofSequence`), and the numbers of
  automorphisms agree (`Interaction.autCard_ofSequence`).
* **From a set to a sequence** (`Interaction.toSequence`): an interaction `Γ` of Definition 6.2
  gives the interaction of the first paper whose instances are those of `Γ`, numbered by a fixed
  enumeration (`Interaction.number`), with the links of `Γ`. Its links match literals on `A`
  (`Interaction.linksMatch_toSequence`), and translating it back gives an interaction isomorphic to
  `Γ` (`Interaction.isoOfSequence`), by renumbering the instances. So it keeps connectedness,
  solvability, closedness, the residual (`Interaction.resolvent_toSequence`), the indices, the
  degree, the weight and the number of automorphisms (`Interaction.connected_toSequence_iff` and
  the lemmas after it); it is admissible on `A` and solvable exactly when `Γ` is connected and
  solvable (`Interaction.connected_solvable_iff_toSequence`), and accepted under closure exactly
  when `Γ` is connected, solvable and closed (`Interaction.accepted_toSequence_iff`); and the
  isomorphisms of two interactions are the isomorphisms on the instances of their sequences
  (`Interaction.isoEquivToSequence`).
* **Both round trips** give isomorphic interactions: `Interaction.isoOfSequence` for a set, and
  `Interaction.isomorphic_toSequence_ofSequence` for a sequence, an isomorphism of the core
  (`TranscendentalSyntax.Interaction.Isomorphic`).

The variables differ between the two kinds: the first paper renames the variable `x` of instance
`n` to `slot n x`, and Definition 6.2 renames the variable `x` of instance `v` to
`Nat.pair (P.code v) x`. On the finitely many variables that occur, the two renamings differ by a
permutation of the variables (`exists_perm_occurrenceItem`); with it, the comparison of
`TranscendentalSyntaxMathlib.Lists.Translation.Occurrences` transfers along the package's invariance under relabelling
positions (`isMatching_imagePairs`, `solvable_imagePairs`, `isClosedOn_imagePairs`,
`residualOn_imagePairs`).

Isomorphic interactions of Definition 6.2 are solvable, closed and have the same residual together
(`Interaction.Iso.solvable_iff`, `Interaction.Iso.closed_iff`,
`Interaction.Iso.residual_eq_of_solvable`) and the same indices (`Interaction.Iso.indices_eq`), by
the remark after Definition 6.2 (`TranscendentalSyntaxMathlib.Lists.Families.Relabelling`, `Contraction.Orbits`).
-/

namespace Contraction

open TranscendentalSyntax Configuration

universe u v

variable {k : Type*} {Symbol : Type u} {I : Type v}

/-! ## Isomorphisms keep solvability, closedness, residuals and indices -/

namespace Interaction

variable {P : Family k Symbol I} {A : Set Symbol} {Γ Γ' : Contraction.Interaction P A}

/-- The multiset of the indices of the instances of an interaction. -/
def indices (Γ : Contraction.Interaction P A) : Multiset I := Γ.instances.val.map Prod.fst

theorem degree_eq_sum_indices (Γ : Contraction.Interaction P A) :
    Γ.degree = (Γ.indices.map P.degree).sum := by
  rw [degree, Family.degreeOf, Finset.sum_eq_multiset_sum, indices, Multiset.map_map]
  rfl

theorem weight_eq_prod_indices [CommMonoid k] (Γ : Contraction.Interaction P A) :
    Γ.weight = (Γ.indices.map P.weight).prod := by
  rw [weight, Family.weightOf, Finset.prod_eq_multiset_prod, indices, Multiset.map_map]
  rfl

namespace Iso

theorem indices_eq (f : Contraction.Interaction.Iso Γ Γ') : Γ'.indices = Γ.indices := by
  classical
  rw [indices, indices, ← f.image_extend, Finset.image_val_of_injOn f.injOn_extend,
    Multiset.map_map]
  exact Multiset.map_congr rfl fun v hv => f.extend_fst v hv

theorem solvable_iff (f : Contraction.Interaction.Iso Γ Γ') : Γ'.Solvable ↔ Γ.Solvable := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_item (P := P) f.injOn_extend f.extend_fst
  rw [Solvable, Solvable, ← f.links_eq]
  exact solvable_imagePairs (injOn_liftOcc f.injOn_extend)
    (fun o ho => hσ o (P.mem_occurrences.1 ho).1) Γ.pairsIn

theorem closed_iff [DecidableEq I] (f : Contraction.Interaction.Iso Γ Γ') :
    Γ'.Closed ↔ Γ.Closed := by
  obtain ⟨σ, hσ⟩ := exists_perm_item (P := P) f.injOn_extend f.extend_fst
  rw [Closed, Closed, ← f.links_eq, ← f.image_extend, ← occurrences_image f.extend_fst]
  exact isClosedOn_imagePairs (injOn_liftOcc f.injOn_extend)
    (fun o ho => hσ o (P.mem_occurrences.1 ho).1) Γ.pairsIn

theorem residual_eq_of_solvable [DecidableEq I] (f : Contraction.Interaction.Iso Γ Γ')
    (hs : Γ.Solvable) : Γ'.residual = Γ.residual := by
  obtain ⟨σ, hσ⟩ := exists_perm_item (P := P) f.injOn_extend f.extend_fst
  rw [residual, residual, ← f.links_eq, ← f.image_extend, ← occurrences_image f.extend_fst]
  exact residualOn_imagePairs (injOn_liftOcc f.injOn_extend)
    (fun o ho => hσ o (P.mem_occurrences.1 ho).1) Γ.pairsIn hs

end Iso

end Interaction

/-! ## Instances and occurrences of a sequence -/

/-- The index of each instance of an interaction of the first paper. -/
def indexAt (δ : TranscendentalSyntax.Interaction I) (t : Fin δ.instances.length) : I :=
  δ.instances[t]

/-- An occurrence of Definition 6.2, read as an occurrence of the first paper: the second
component of its instance, and its position. -/
def toOccurrence (o : (I × ℕ) × ℕ) : Occurrence := ⟨o.1.2, o.2⟩

@[simp] theorem toOccurrence_inst (o : (I × ℕ) × ℕ) : (toOccurrence o).inst = o.1.2 := rfl

@[simp] theorem toOccurrence_pos (o : (I × ℕ) × ℕ) : (toOccurrence o).pos = o.2 := rfl

section Sequence

variable [DecidableEq I] {P : Family k Symbol I} {δ : TranscendentalSyntax.Interaction I}

omit [DecidableEq I] in
theorem item_indexAt (t : Fin δ.instances.length) (p : ℕ) :
    δ.item P.clause ⟨t, p⟩ = (P.clause (indexAt δ t))[p]? := by
  simp [TranscendentalSyntax.Interaction.item, indexAt]

theorem mem_occurrences_instancesOf {o : (I × ℕ) × ℕ} :
    o ∈ P.occurrences (instancesOf (indexAt δ)) ↔
      ∃ t : Fin δ.instances.length, o.1 = (indexAt δ t, (t : ℕ)) ∧
        o.2 < (P.clause (indexAt δ t)).length := by
  rw [P.mem_occurrences, mem_instancesOf]
  constructor
  · rintro ⟨⟨t, ht⟩, hp⟩
    rw [← ht] at hp
    exact ⟨t, ht.symm, hp⟩
  · rintro ⟨t, ht, hp⟩
    refine ⟨⟨t, ht.symm⟩, ?_⟩
    rw [ht]
    exact hp

theorem item_toOccurrence {o : (I × ℕ) × ℕ} (ho : o ∈ P.occurrences (instancesOf (indexAt δ))) :
    δ.item P.clause (toOccurrence o) = some ((P.clause o.1.1)[o.2]'
      (P.mem_occurrences.1 ho).2) := by
  obtain ⟨t, ht, hp⟩ := mem_occurrences_instancesOf.1 ho
  obtain ⟨⟨i, n⟩, p⟩ := o
  simp only [Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl⟩ := ht
  rw [show toOccurrence (((indexAt δ t, (t : ℕ)), p) : (I × ℕ) × ℕ) = ⟨t, p⟩ from rfl,
    item_indexAt, List.getElem?_eq_getElem hp]

theorem injOn_toOccurrence :
    Set.InjOn toOccurrence (P.occurrences (instancesOf (indexAt δ)) : Set ((I × ℕ) × ℕ)) := by
  intro o ho o' ho' he
  obtain ⟨t, ht, -⟩ := mem_occurrences_instancesOf.1 (Finset.mem_coe.1 ho)
  obtain ⟨t', ht', -⟩ := mem_occurrences_instancesOf.1 (Finset.mem_coe.1 ho')
  have h₁ : (t : ℕ) = t' := by
    have := congrArg Occurrence.inst he
    simp only [toOccurrence_inst, ht, ht'] at this
    exact this
  have h₂ : o.2 = o'.2 := congrArg Occurrence.pos he
  have h₃ : t = t' := Fin.ext h₁
  subst h₃
  exact Prod.ext (ht.trans ht'.symm) h₂

theorem image_toOccurrence :
    (P.occurrences (instancesOf (indexAt δ))).image toOccurrence = occurrenceSet P.clause δ := by
  ext o
  rw [Finset.mem_image, mem_occurrenceSet]
  constructor
  · rintro ⟨o', ho', rfl⟩
    exact ⟨_, item_toOccurrence ho'⟩
  · rintro ⟨x, hx⟩
    have hlt := TranscendentalSyntax.Interaction.inst_lt_of_item_eq_some hx
    have hx' := hx
    rw [show o = ⟨(⟨o.inst, hlt⟩ : Fin δ.instances.length), o.pos⟩ from rfl, item_indexAt] at hx'
    refine ⟨((indexAt δ ⟨o.inst, hlt⟩, o.inst), o.pos), ?_, rfl⟩
    exact mem_occurrences_instancesOf.2 ⟨⟨o.inst, hlt⟩, rfl, (List.getElem?_eq_some_iff.1 hx').1⟩

/-- **The two renamings of variables differ by a permutation** on the occurrences of the
instances: the first paper's `slot n x` and Definition 6.2's `Nat.pair (P.code (iₙ, n)) x`. -/
theorem exists_perm_occurrenceItem (P : Family k Symbol I) (δ : TranscendentalSyntax.Interaction I) :
    ∃ σ : Equiv.Perm ℕ, ∀ o ∈ P.occurrences (instancesOf (indexAt δ)),
      occurrenceItem P.clause δ (toOccurrence o) = (P.item o).rename σ := by
  classical
  let V := instancesOf (indexAt δ)
  let f : ℕ → ℕ := fun y =>
    if h : ∃ v ∈ V, P.code v = (Nat.unpair y).1 then slot h.choose.2 (Nat.unpair y).2 else y
  have hf : ∀ v ∈ V, ∀ x, f (Nat.pair (P.code v) x) = slot v.2 x := by
    intro v hv x
    have hex : ∃ w ∈ V, P.code w = (Nat.unpair (Nat.pair (P.code v) x)).1 :=
      ⟨v, hv, by rw [Nat.unpair_pair]⟩
    have hc : hex.choose = v :=
      P.code_injective (hex.choose_spec.2.trans (by rw [Nat.unpair_pair]))
    simp only [f]
    rw [dite_eq_left hex, hc, Nat.unpair_pair]
  let S : Finset ℕ := V.biUnion fun v =>
    ((P.clause v.1).flatMap TranscendentalSyntax.Item.vars).toFinset.image (Nat.pair (P.code v))
  have hS : ∀ y ∈ S, ∃ v ∈ V, ∃ x, y = Nat.pair (P.code v) x := by
    intro y hy
    obtain ⟨v, hv, hy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨v, hv, x, rfl⟩
  obtain ⟨σ, hσ, -⟩ := exists_perm_extend (S := S) (V := S ∪ S.image f) (f := f)
    Finset.subset_union_left
    (fun y hy => Finset.mem_union_right _ (Finset.mem_image_of_mem f hy)) (by
      intro y hy y' hy' he
      obtain ⟨v, hv, x, rfl⟩ := hS y hy
      obtain ⟨v', hv', x', rfl⟩ := hS y' hy'
      rw [hf v hv, hf v' hv', slot_inj] at he
      obtain ⟨t, rfl⟩ := mem_instancesOf.1 hv
      obtain ⟨t', rfl⟩ := mem_instancesOf.1 hv'
      have : t = t' := Fin.ext he.1
      rw [this, he.2])
  refine ⟨σ, fun o ho => ?_⟩
  have hp := (P.mem_occurrences.1 ho).2
  rw [occurrenceItem_of_item (item_toOccurrence ho), Family.item, Item.rename_rename,
    List.getD_eq_getElem _ _ hp]
  refine Item.rename_congr fun x hx => ?_
  rw [Function.comp_apply, hσ, hf o.1 (P.mem_occurrences.1 ho).1]
  · rfl
  · refine Finset.mem_biUnion.2 ⟨o.1, (P.mem_occurrences.1 ho).1, Finset.mem_image_of_mem _ ?_⟩
    rw [List.mem_toFinset, List.mem_flatMap]
    exact ⟨_, List.getElem_mem hp, hx⟩

end Sequence

/-! ## From a sequence to a set -/

namespace Family

variable [DecidableEq I] (P : Family k Symbol I)

/-- The links of an interaction of the first paper, as pairs of occurrences of Definition 6.2: the
pairs of occurrences of its instances that are linked, with a positive literal first. -/
noncomputable def linksOf (δ : TranscendentalSyntax.Interaction I) :
    Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ)) :=
  (P.occurrences (instancesOf (indexAt δ)) ×ˢ P.occurrences (instancesOf (indexAt δ))).filter
    fun Q => δ.Linked (toOccurrence Q.1) (toOccurrence Q.2) ∧
      PositiveAt P.clause δ (toOccurrence Q.1)

variable {P}

theorem mem_linksOf {δ : TranscendentalSyntax.Interaction I} {Q : ((I × ℕ) × ℕ) × ((I × ℕ) × ℕ)} :
    Q ∈ P.linksOf δ ↔ Q.1 ∈ P.occurrences (instancesOf (indexAt δ)) ∧
      Q.2 ∈ P.occurrences (instancesOf (indexAt δ)) ∧
      δ.Linked (toOccurrence Q.1) (toOccurrence Q.2) ∧ PositiveAt P.clause δ (toOccurrence Q.1) := by
  rw [linksOf, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem pairsIn_linksOf (δ : TranscendentalSyntax.Interaction I) :
    PairsIn (P.occurrences (instancesOf (indexAt δ))) (P.linksOf δ) :=
  fun _ hQ => ⟨(mem_linksOf.1 hQ).1, (mem_linksOf.1 hQ).2.1⟩

theorem imagePairs_linksOf (δ : TranscendentalSyntax.Interaction I) :
    imagePairs toOccurrence (P.linksOf δ) = orientedLinks P.clause δ := by
  ext Q'
  rw [mem_imagePairs, mem_orientedLinks]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨h₁, h₂, hl, hp⟩ := mem_linksOf.1 hQ
    rw [← image_toOccurrence (P := P)]
    exact ⟨Finset.mem_image_of_mem _ h₁, Finset.mem_image_of_mem _ h₂, hl, hp⟩
  · obtain ⟨q₁, q₂⟩ := Q'
    rintro ⟨h₁, h₂, hl, hp⟩
    rw [← image_toOccurrence (P := P), Finset.mem_image] at h₁ h₂
    obtain ⟨o₁, ho₁, rfl⟩ := h₁
    obtain ⟨o₂, ho₂, rfl⟩ := h₂
    exact ⟨(o₁, o₂), mem_linksOf.2 ⟨ho₁, ho₂, hl, hp⟩, rfl⟩

end Family

namespace Interaction

variable [DecidableEq I] {P : Family k Symbol I} {A : Set Symbol}

/-- **From a sequence to a set.** The interaction of Definition 6.2 of an interaction `δ` of the
first paper whose links match literals on `A`: the instances `(iₙ, n)` for the instances
`i₀, i₁, …` of `δ`, and the links of `δ`, each with its positive end first. -/
noncomputable def ofSequence (δ : TranscendentalSyntax.Interaction I)
    (h : LinksMatch P.clause (· ∈ A) δ) : Contraction.Interaction P A where
  instances := instancesOf (indexAt δ)
  links := P.linksOf δ
  isMatching := by
    obtain ⟨σ, hσ⟩ := exists_perm_occurrenceItem P δ
    refine (isMatching_imagePairs injOn_toOccurrence hσ (Family.pairsIn_linksOf δ)).1 ?_
    rw [Family.imagePairs_linksOf]
    exact h.isMatching
  mem_instances Q hQ := ⟨(P.mem_occurrences.1 (Family.pairsIn_linksOf δ Q hQ).1).1,
    (P.mem_occurrences.1 (Family.pairsIn_linksOf δ Q hQ).2).1⟩

variable {δ : TranscendentalSyntax.Interaction I} (h : LinksMatch P.clause (· ∈ A) δ)

@[simp] theorem ofSequence_instances : (ofSequence δ h).instances = instancesOf (indexAt δ) := rfl

@[simp] theorem ofSequence_links : (ofSequence δ h).links = P.linksOf δ := rfl

include h in
/-- **Solvability.** -/
theorem solvable_ofSequence_iff : (ofSequence δ h).Solvable ↔ δ.Solvable P.clause := by
  obtain ⟨σ, hσ⟩ := exists_perm_occurrenceItem P δ
  rw [Solvable, ofSequence_links, ← solvable_imagePairs injOn_toOccurrence hσ
    (Family.pairsIn_linksOf δ), Family.imagePairs_linksOf]
  exact h.solvable_iff

/-- **Closedness**: complete for closure. -/
theorem closed_ofSequence_iff :
    (ofSequence δ h).Closed ↔ δ.Complete P.clause (· ∈ A) .closed := by
  obtain ⟨σ, hσ⟩ := exists_perm_occurrenceItem P δ
  rw [Closed, ofSequence_links, ofSequence_instances, ← isClosedOn_imagePairs injOn_toOccurrence hσ
    (Family.pairsIn_linksOf δ), Family.imagePairs_linksOf, image_toOccurrence]
  exact h.isClosedOn_iff

/-- **The residual is the resolvent.** -/
theorem residual_ofSequence [DecidableEq Symbol] (hs : δ.Solvable P.clause) :
    (ofSequence δ h).residual = Configuration.mk (δ.resolvent P.clause) := by
  obtain ⟨σ, hσ⟩ := exists_perm_occurrenceItem P δ
  have hs' : Contraction.Solvable P.item (P.linksOf δ) := (solvable_ofSequence_iff h).2 hs
  rw [residual, ofSequence_links, ofSequence_instances, ← residualOn_imagePairs injOn_toOccurrence
    hσ (Family.pairsIn_linksOf δ) hs', Family.imagePairs_linksOf, image_toOccurrence]
  exact h.residualOn_eq hs

/-- **Indices.** The translation has the indices of `δ`. -/
theorem indices_ofSequence : (ofSequence δ h).indices = (δ.instances : Multiset I) := by
  rw [indices, ofSequence_instances, instancesOf, Finset.map_val, Multiset.map_map]
  have : (Prod.fst ∘ instanceAt (indexAt δ)) = indexAt δ := rfl
  rw [this, Fin.univ_val_map]
  exact congrArg _ List.ofFn_getElem

theorem degree_ofSequence : (ofSequence δ h).degree = (δ.instances.map P.degree).sum := by
  rw [degree_eq_sum_indices, indices_ofSequence, Multiset.map_coe, Multiset.sum_coe]

theorem weight_ofSequence [CommMonoid k] :
    (ofSequence δ h).weight = (δ.instances.map P.weight).prod := by
  rw [weight_eq_prod_indices, indices_ofSequence, Multiset.map_coe, Multiset.prod_coe]

/-! ### Connectedness -/

include h in
theorem linked_linksOf_iff {t s : Fin δ.instances.length} :
    Contraction.Linked (P.linksOf δ) (indexAt δ t, (t : ℕ)) (indexAt δ s, (s : ℕ)) ↔
      δ.Adjacent t s := by
  constructor
  · rintro ⟨Q, hQ, hts⟩
    obtain ⟨-, -, hl, -⟩ := Family.mem_linksOf.1 hQ
    have key : ∀ {a b : ℕ}, Q.1.1.2 = a → Q.2.1.2 = b → δ.Adjacent a b := by
      rintro a b rfl rfl
      rcases hl with hl | hl
      · exact ⟨_, hl, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, hl, .inr ⟨rfl, rfl⟩⟩
    rcases hts with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact key (by rw [h₁]) (by rw [h₂])
    · exact (key (by rw [h₁]) (by rw [h₂])).symm
  · rintro ⟨l, hl, hts⟩
    have hlink : δ.Linked l.1 l.2 := Or.inl hl
    have hmem : ∀ {o o' : Occurrence}, (o, o') ∈ orientedLinks P.clause δ →
        ∃ Q ∈ P.linksOf δ, toOccurrence Q.1 = o ∧ toOccurrence Q.2 = o' := by
      intro o o' ho
      rw [← Family.imagePairs_linksOf, mem_imagePairs] at ho
      obtain ⟨Q, hQ, he⟩ := ho
      exact ⟨Q, hQ, congrArg Prod.fst he, congrArg Prod.snd he⟩
    have hinst : ∀ {Q : ((I × ℕ) × ℕ) × ((I × ℕ) × ℕ)}, Q ∈ P.linksOf δ → ∀ {u : Fin _},
        (toOccurrence Q.1).inst = u → Q.1.1 = (indexAt δ u, (u : ℕ)) := by
      intro Q hQ u hu
      obtain ⟨t', ht', -⟩ := mem_occurrences_instancesOf.1 (Family.mem_linksOf.1 hQ).1
      rw [ht']
      have : t' = u := Fin.ext (by rw [← hu, toOccurrence_inst, ht'])
      rw [this]
    have hinst₂ : ∀ {Q : ((I × ℕ) × ℕ) × ((I × ℕ) × ℕ)}, Q ∈ P.linksOf δ → ∀ {u : Fin _},
        (toOccurrence Q.2).inst = u → Q.2.1 = (indexAt δ u, (u : ℕ)) := by
      intro Q hQ u hu
      obtain ⟨t', ht', -⟩ := mem_occurrences_instancesOf.1 (Family.mem_linksOf.1 hQ).2.1
      rw [ht']
      have : t' = u := Fin.ext (by rw [← hu, toOccurrence_inst, ht'])
      rw [this]
    rcases h.linked_iff.1 hlink with ho | ho <;> obtain ⟨Q, hQ, h₁, h₂⟩ := hmem ho <;>
      rcases hts with ⟨ht, hs⟩ | ⟨ht, hs⟩
    all_goals first
      | exact ⟨Q, hQ, .inl ⟨hinst hQ (by rwa [h₁]), hinst₂ hQ (by rwa [h₂])⟩⟩
      | exact ⟨Q, hQ, .inr ⟨hinst hQ (by rwa [h₁]), hinst₂ hQ (by rwa [h₂])⟩⟩

include h in
theorem reflTransGen_linksOf_iff {t s : Fin δ.instances.length} :
    Relation.ReflTransGen (Contraction.Linked (P.linksOf δ)) (indexAt δ t, (t : ℕ))
      (indexAt δ s, (s : ℕ)) ↔ δ.Reaches t s := by
  constructor
  · intro hr
    suffices ∀ w, Relation.ReflTransGen (Contraction.Linked (P.linksOf δ))
        (indexAt δ t, (t : ℕ)) w → ∃ u : Fin δ.instances.length,
          w = (indexAt δ u, (u : ℕ)) ∧ δ.Reaches t u by
      obtain ⟨u, hu, hr'⟩ := this _ hr
      have : s = u := Fin.ext (congrArg Prod.snd hu)
      rwa [this]
    intro w hw
    induction hw with
    | refl => exact ⟨t, rfl, .refl _⟩
    | @tail w w' _ hl ih =>
      obtain ⟨u, rfl, hru⟩ := ih
      have hw' : ∃ u' : Fin δ.instances.length, w' = (indexAt δ u', (u' : ℕ)) := by
        obtain ⟨Q, hQ, hQe⟩ := hl
        have hin := (ofSequence δ h).mem_instances Q hQ
        rcases hQe with ⟨-, he⟩ | ⟨he, -⟩
        · obtain ⟨u', hu'⟩ := mem_instancesOf.1 (he ▸ hin.2)
          exact ⟨u', hu'.symm⟩
        · obtain ⟨u', hu'⟩ := mem_instancesOf.1 (he ▸ hin.1)
          exact ⟨u', hu'.symm⟩
      obtain ⟨u', rfl⟩ := hw'
      exact ⟨u', rfl, hru.tail ((linked_linksOf_iff h).1 hl)⟩
  · intro hr
    suffices ∀ n m, δ.Reaches n m → ∀ (hn : n < δ.instances.length)
        (hm : m < δ.instances.length), Relation.ReflTransGen (Contraction.Linked (P.linksOf δ))
          (indexAt δ ⟨n, hn⟩, n) (indexAt δ ⟨m, hm⟩, m) from this t s hr t.2 s.2
    intro n m hnm
    induction hnm with
    | refl => exact fun _ _ => .refl
    | @tail m k _ hadj ih =>
      intro hn hk
      have hm : m < δ.instances.length := by
        obtain ⟨l, hl, hj⟩ := hadj
        have := h.linksAtInstances l hl
        rcases hj with ⟨h₁, -⟩ | ⟨-, h₂⟩
        · rw [← h₁]
          exact this.1
        · rw [← h₂]
          exact this.2
      exact (ih hn hm).tail ((linked_linksOf_iff h (t := ⟨m, hm⟩) (s := ⟨k, hk⟩)).2 hadj)

/-- **Connectedness.** The translation is connected exactly when `δ` has an instance and every
instance is reached from the first. -/
theorem connected_ofSequence_iff : (ofSequence δ h).Connected ↔
    δ.instances ≠ [] ∧ ∀ n < δ.instances.length, δ.Reaches 0 n := by
  rw [Connected, IsConnected, ofSequence_instances, ofSequence_links]
  constructor
  · rintro ⟨⟨v, hv⟩, hc⟩
    obtain ⟨t, rfl⟩ := mem_instancesOf.1 hv
    have hpos : 0 < δ.instances.length := lt_of_le_of_lt (Nat.zero_le _) t.2
    refine ⟨List.ne_nil_of_length_pos hpos, fun n hn => ?_⟩
    have := hc _ (mem_instancesOf.2 ⟨⟨0, hpos⟩, rfl⟩) _ (mem_instancesOf.2 ⟨⟨n, hn⟩, rfl⟩)
    exact (reflTransGen_linksOf_iff h).1 this
  · rintro ⟨hne, hc⟩
    have hpos : 0 < δ.instances.length := List.length_pos_iff.2 hne
    refine ⟨⟨_, mem_instancesOf.2 ⟨⟨0, hpos⟩, rfl⟩⟩, fun v hv w hw => ?_⟩
    obtain ⟨t, rfl⟩ := mem_instancesOf.1 hv
    obtain ⟨s, rfl⟩ := mem_instancesOf.1 hw
    exact (reflTransGen_linksOf_iff h).2 ((hc t t.2).symm.trans (hc s s.2))

/-- **Acceptance.** An interaction of the first paper whose links match literals on `A` is
accepted under closure exactly when its translation is connected, solvable and closed. -/
theorem accepted_iff_ofSequence : δ.Accepted P.clause (· ∈ A) .closed ↔
    (ofSequence δ h).Connected ∧ (ofSequence δ h).Solvable ∧ (ofSequence δ h).Closed := by
  rw [connected_ofSequence_iff h, solvable_ofSequence_iff h, closed_ofSequence_iff h]
  constructor
  · intro ha
    exact ⟨⟨ha.admissible.nonempty, ha.admissible.connected⟩, ha.solvable, ha.complete⟩
  · rintro ⟨⟨hne, hc⟩, hs, hcl⟩
    exact ⟨admissible_of_linksMatch h hs hne hc, hs, hcl⟩

/-- **The paragraph after Definition 6.2**, from sequences: the translation is connected and
solvable exactly when `δ` is admissible on `A` and solvable. -/
theorem connected_solvable_ofSequence_iff :
    (ofSequence δ h).Connected ∧ (ofSequence δ h).Solvable ↔
      δ.Admissible P.clause (· ∈ A) ∧ δ.Solvable P.clause := by
  rw [connected_ofSequence_iff h, solvable_ofSequence_iff h]
  constructor
  · rintro ⟨⟨hne, hc⟩, hs⟩
    exact ⟨admissible_of_linksMatch h hs hne hc, hs⟩
  · rintro ⟨ha, hs⟩
    exact ⟨⟨ha.nonempty, ha.connected⟩, hs⟩

/-! ### Isomorphisms -/

omit [DecidableEq I] in
theorem literal_indexAt (t : Fin δ.instances.length) (p : ℕ) :
    δ.literal P.clause ⟨t, p⟩ = ((P.clause (indexAt δ t))[p]?).bind Item.literal? := by
  rw [TranscendentalSyntax.Interaction.literal, item_indexAt]

omit [DecidableEq I] in
theorem positiveAt_indexAt {δ' : TranscendentalSyntax.Interaction I} {t : Fin δ.instances.length}
    {t' : Fin δ'.instances.length} (he : indexAt δ' t' = indexAt δ t) (p : ℕ) :
    PositiveAt P.clause δ' ⟨t', p⟩ ↔ PositiveAt P.clause δ ⟨t, p⟩ := by
  rw [PositiveAt, PositiveAt, literal_indexAt, literal_indexAt, he]

theorem mem_occurrences_indexAt {t : Fin δ.instances.length} {p : ℕ} :
    ((indexAt δ t, (t : ℕ)), p) ∈ P.occurrences (instancesOf (indexAt δ)) ↔
      p < (P.clause (indexAt δ t)).length := by
  rw [P.mem_occurrences]
  exact and_iff_right (mem_instancesOf.2 ⟨t, rfl⟩)

theorem mem_linksOf_indexAt {t s : Fin δ.instances.length} {p q : ℕ} :
    (((indexAt δ t, (t : ℕ)), p), ((indexAt δ s, (s : ℕ)), q)) ∈ P.linksOf δ ↔
      p < (P.clause (indexAt δ t)).length ∧ q < (P.clause (indexAt δ s)).length ∧
        δ.Linked ⟨t, p⟩ ⟨s, q⟩ ∧ PositiveAt P.clause δ ⟨t, p⟩ := by
  rw [Family.mem_linksOf]
  exact and_congr mem_occurrences_indexAt (and_congr mem_occurrences_indexAt Iff.rfl)

include h in
/-- Two occurrences are linked exactly when the translation has a link between them, in one of the
two orders. -/
theorem linked_iff_mem_linksOf {t s : Fin δ.instances.length} {p q : ℕ} :
    δ.Linked ⟨t, p⟩ ⟨s, q⟩ ↔
      (((indexAt δ t, (t : ℕ)), p), ((indexAt δ s, (s : ℕ)), q)) ∈ P.linksOf δ ∨
        (((indexAt δ s, (s : ℕ)), q), ((indexAt δ t, (t : ℕ)), p)) ∈ P.linksOf δ := by
  rw [mem_linksOf_indexAt, mem_linksOf_indexAt]
  have hlt : ∀ {u : Fin δ.instances.length} {r : ℕ} {a : Literal Symbol},
      δ.literal P.clause ⟨u, r⟩ = some a → r < (P.clause (indexAt δ u)).length := by
    intro u r a ha
    have hx := TranscendentalSyntax.Interaction.literal_eq_some.1 ha
    rw [item_indexAt] at hx
    exact (List.getElem?_eq_some_iff.1 hx).1
  constructor
  · intro hl
    obtain ⟨a, b, ha, hb, -⟩ := h.literals_of_linked hl
    rcases h.linked_iff.1 hl with ho | ho
    · exact .inl ⟨hlt ha, hlt hb, hl, (h.mem_orientedLinks_iff.1 ho).2⟩
    · exact .inr ⟨hlt hb, hlt ha, hl.symm, (h.mem_orientedLinks_iff.1 ho).2⟩
  · rintro (⟨-, -, hl, -⟩ | ⟨-, -, hl, -⟩)
    · exact hl
    · exact hl.symm

/-- The instances of the translation, numbered by the instances of `δ`. -/
noncomputable def instancesEquiv : Fin δ.instances.length ≃ (ofSequence δ h).instances :=
  Labelled.instEquiv (indexAt δ)

theorem instancesEquiv_apply (t : Fin δ.instances.length) :
    (instancesEquiv h t : I × ℕ) = (indexAt δ t, (t : ℕ)) := rfl

omit [DecidableEq I] in
theorem indexAt_instanceIso {δ' : TranscendentalSyntax.Interaction I} (f : InstanceIso δ δ')
    (t : Fin δ.instances.length) : indexAt δ' (f.toEquiv t) = indexAt δ t :=
  f.index_eq t

variable {δ' : TranscendentalSyntax.Interaction I} (h' : LinksMatch P.clause (· ∈ A) δ')

/-- The isomorphism of the translations given by an isomorphism on the instances. -/
noncomputable def isoOfInstanceIso (f : InstanceIso δ δ') :
    Contraction.Interaction.Iso (ofSequence δ h) (ofSequence δ' h') where
  toEquiv := (instancesEquiv h).symm.trans (f.toEquiv.trans (instancesEquiv h'))
  index_eq v := by
    obtain ⟨t, rfl⟩ := (instancesEquiv h).surjective v
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, instancesEquiv_apply]
    exact indexAt_instanceIso f t
  links_iff v w p q := by
    obtain ⟨t, rfl⟩ := (instancesEquiv h).surjective v
    obtain ⟨s, rfl⟩ := (instancesEquiv h).surjective w
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, instancesEquiv_apply, ofSequence_links]
    rw [mem_linksOf_indexAt, mem_linksOf_indexAt, indexAt_instanceIso f t, indexAt_instanceIso f s,
      positiveAt_indexAt (indexAt_instanceIso f t), ← f.linked_iff]

/-- The bijection of instances of an isomorphism of the translations. -/
noncomputable def instanceEquivOfIso
    (g : Contraction.Interaction.Iso (ofSequence δ h) (ofSequence δ' h')) :
    Fin δ.instances.length ≃ Fin δ'.instances.length :=
  (instancesEquiv h).trans (g.toEquiv.trans (instancesEquiv h').symm)

theorem coe_iso_instancesEquiv
    (g : Contraction.Interaction.Iso (ofSequence δ h) (ofSequence δ' h'))
    (t : Fin δ.instances.length) :
    (g.toEquiv (instancesEquiv h t) : I × ℕ) =
      (indexAt δ' (instanceEquivOfIso h h' g t), (instanceEquivOfIso h h' g t : ℕ)) := by
  rw [← instancesEquiv_apply h']
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ _).symm

theorem indexAt_instanceEquivOfIso
    (g : Contraction.Interaction.Iso (ofSequence δ h) (ofSequence δ' h'))
    (t : Fin δ.instances.length) : indexAt δ' (instanceEquivOfIso h h' g t) = indexAt δ t := by
  have := g.index_eq (instancesEquiv h t)
  rw [coe_iso_instancesEquiv, instancesEquiv_apply] at this
  exact this

/-- The isomorphism on the instances given by an isomorphism of the translations. -/
noncomputable def instanceIsoOfIso
    (g : Contraction.Interaction.Iso (ofSequence δ h) (ofSequence δ' h')) : InstanceIso δ δ' where
  toEquiv := instanceEquivOfIso h h' g
  index_eq n := indexAt_instanceEquivOfIso h h' g n
  linked_iff n m p q := by
    have key := fun n m => g.links_iff (instancesEquiv h n) (instancesEquiv h m)
    simp only [instancesEquiv_apply, coe_iso_instancesEquiv, ofSequence_links] at key
    rw [linked_iff_mem_linksOf h, linked_iff_mem_linksOf h', key n m p q, key m n q p]

/-- **Isomorphisms.** The isomorphisms on the instances of two interactions of the first paper
whose links match literals are the isomorphisms of their translations. -/
noncomputable def isoEquiv :
    InstanceIso δ δ' ≃ Contraction.Interaction.Iso (ofSequence δ h) (ofSequence δ' h') where
  toFun := isoOfInstanceIso h h'
  invFun := instanceIsoOfIso h h'
  left_inv f := InstanceIso.ext (Equiv.ext fun t => by
    show (instancesEquiv h').symm
      (instancesEquiv h' (f.toEquiv ((instancesEquiv h).symm (instancesEquiv h t)))) = f.toEquiv t
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
  right_inv g := Contraction.Interaction.Iso.ext (Equiv.ext fun v => by
    show instancesEquiv h' ((instancesEquiv h').symm
      (g.toEquiv (instancesEquiv h ((instancesEquiv h).symm v)))) = g.toEquiv v
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])

theorem isomorphic_iff_ofSequence : TranscendentalSyntax.Interaction.Isomorphic δ δ' ↔
    Nonempty (Contraction.Interaction.Iso (ofSequence δ h) (ofSequence δ' h')) :=
  (isomorphic_iff_nonempty_instanceIso h.linksAtInstances h'.linksAtInstances).trans
    (isoEquiv h h').nonempty_congr

/-- **The number of automorphisms.** -/
theorem autCard_ofSequence : (ofSequence δ h).autCard = InstanceIso.autCard δ :=
  (Nat.card_congr (isoEquiv h h)).symm

/-! ## From a set to a sequence -/

section ToSequence

variable {Γ Γ' : Contraction.Interaction P A}

variable (Γ) in
/-- The number of an instance in a fixed enumeration of the instances of `Γ`; `0` for a pair that
is not an instance. -/
noncomputable def number (v : I × ℕ) : ℕ :=
  if hv : v ∈ Γ.instances then (Γ.instances.equivFin ⟨v, hv⟩ : ℕ) else 0

variable (Γ) in
/-- The index of the instance numbered `t`. -/
noncomputable def indexOf (t : Fin Γ.instances.card) : I := (Γ.instances.equivFin.symm t : I × ℕ).1

variable (Γ) in
/-- An occurrence of `Γ` as an occurrence of the first paper: its instance replaced by its
number. -/
noncomputable def numberedOccurrence (o : (I × ℕ) × ℕ) : Occurrence := ⟨number Γ o.1, o.2⟩

variable (Γ) in
/-- **From a set to a sequence.** The interaction of the first paper of an interaction `Γ` of
Definition 6.2: its instances, numbered, and its links. -/
noncomputable def toSequence : TranscendentalSyntax.Interaction I where
  instances := List.ofFn (indexOf Γ)
  links := Γ.links.toList.map fun Q => (numberedOccurrence Γ Q.1, numberedOccurrence Γ Q.2)

@[simp] theorem toSequence_instances : (toSequence Γ).instances = List.ofFn (indexOf Γ) := rfl

@[simp] theorem toSequence_links : (toSequence Γ).links =
    Γ.links.toList.map fun Q => (numberedOccurrence Γ Q.1, numberedOccurrence Γ Q.2) := rfl

theorem number_of_mem {v : I × ℕ} (hv : v ∈ Γ.instances) :
    number Γ v = Γ.instances.equivFin ⟨v, hv⟩ := by
  rw [number, dite_eq_left hv]

theorem number_lt {v : I × ℕ} (hv : v ∈ Γ.instances) : number Γ v < Γ.instances.card := by
  rw [number_of_mem hv]
  exact Fin.isLt _

theorem number_injOn : Set.InjOn (number Γ) Γ.instances := by
  intro v hv w hw he
  rw [number_of_mem hv, number_of_mem hw] at he
  exact congrArg Subtype.val (Γ.instances.equivFin.injective (Fin.ext he))

theorem indexOf_number {v : I × ℕ} (hv : v ∈ Γ.instances) :
    indexOf Γ ⟨number Γ v, number_lt hv⟩ = v.1 := by
  have : (⟨number Γ v, number_lt hv⟩ : Fin Γ.instances.card) = Γ.instances.equivFin ⟨v, hv⟩ :=
    Fin.ext (number_of_mem hv)
  rw [indexOf, this, Equiv.symm_apply_apply]

theorem length_toSequence : (toSequence Γ).instances.length = Γ.instances.card :=
  List.length_ofFn

theorem indexAt_toSequence {v : I × ℕ} (hv : v ∈ Γ.instances)
    (ht : number Γ v < (toSequence Γ).instances.length) :
    indexAt (toSequence Γ) ⟨number Γ v, ht⟩ = v.1 := by
  simp only [indexAt, Fin.getElem_fin, toSequence_instances, List.getElem_ofFn]
  exact indexOf_number hv

theorem item_toSequence {o : (I × ℕ) × ℕ} (ho : o.1 ∈ Γ.instances) :
    (toSequence Γ).item P.clause (numberedOccurrence Γ o) = (P.clause o.1.1)[o.2]? := by
  show ((toSequence Γ).instances[number Γ o.1]?).bind (fun i => (P.clause i)[o.2]?) = _
  rw [toSequence_instances, List.getElem?_ofFn, dite_eq_left (number_lt ho), Option.bind_some,
    indexOf_number ho]

theorem literal_toSequence_of_head {o : (I × ℕ) × ℕ} (ho : o.1 ∈ Γ.instances) {s : Sign}
    {f : Symbol} (hh : Item.head (P.item o) = some (s, f)) :
    ∃ a : Literal Symbol, (toSequence Γ).literal P.clause (numberedOccurrence Γ o) = some a ∧
      a.sign = s ∧ a.symbol = f := by
  have hlt : o.2 < (P.clause o.1.1).length := by
    by_contra h'
    rw [P.head_item_of_le (not_lt.1 h')] at hh
    cases hh
  rw [Family.item, List.getD_eq_getElem _ _ hlt, Item.head_rename] at hh
  rw [TranscendentalSyntax.Interaction.literal, item_toSequence ho, List.getElem?_eq_getElem hlt,
    Option.bind_some]
  cases hx : (P.clause o.1.1)[o.2] with
  | term t =>
    rw [hx] at hh
    cases hh
  | literal a =>
    rw [hx] at hh
    simp only [Item.head, Option.some.injEq, Prod.mk.injEq] at hh
    exact ⟨a, rfl, hh.1, hh.2⟩

theorem numberedOccurrence_injOn {o o' : (I × ℕ) × ℕ} (ho : o.1 ∈ Γ.instances)
    (ho' : o'.1 ∈ Γ.instances) (he : numberedOccurrence Γ o = numberedOccurrence Γ o') : o = o' :=
  Prod.ext (number_injOn ho ho' (congrArg Occurrence.inst he)) (congrArg Occurrence.pos he)

variable (Γ) in
/-- The links of the interaction of the first paper match literals on `A`. -/
theorem linksMatch_toSequence : LinksMatch P.clause (· ∈ A) (toSequence Γ) where
  literals l hl := by
    rw [toSequence_links, List.mem_map] at hl
    obtain ⟨Q, hQ, rfl⟩ := hl
    rw [Finset.mem_toList] at hQ
    obtain ⟨f, hf, h₁, h₂⟩ := Γ.isMatching.isPair Q hQ
    have hin := Γ.mem_instances Q hQ
    obtain ⟨a, ha, has, haf⟩ := literal_toSequence_of_head hin.1 h₁
    obtain ⟨b, hb, hbs, hbf⟩ := literal_toSequence_of_head hin.2 h₂
    refine ⟨a, b, ha, hb, show a.symbol ∈ A from haf ▸ hf, ?_, haf.trans hbf.symm⟩
    rw [has, hbs]
    decide
  disjoint := by
    refine TranscendentalSyntax.Interaction.endpoints_nodup_iff.2 ⟨?_, ?_⟩
    · intro l hl
      rw [toSequence_links, List.mem_map] at hl
      obtain ⟨Q, hQ, rfl⟩ := hl
      rw [Finset.mem_toList] at hQ
      have hin := Γ.mem_instances Q hQ
      intro he
      exact (Γ.isMatching.isPair Q hQ).fst_ne_snd (Γ.isMatching.isPair Q hQ)
        (numberedOccurrence_injOn hin.1 hin.2 he)
    · rw [toSequence_links, List.pairwise_map]
      refine (Finset.nodup_toList _).pairwise_of_forall_ne fun Q hQ Q' hQ' hne => ?_
      rw [Finset.mem_toList] at hQ hQ'
      have hin := Γ.mem_instances Q hQ
      have hin' := Γ.mem_instances Q' hQ'
      obtain ⟨d₁, d₂, d₃, d₄⟩ := Γ.isMatching.disjoint hQ hQ' hne
      exact ⟨fun e => d₁ (numberedOccurrence_injOn hin.1 hin'.1 e),
        fun e => d₂ (numberedOccurrence_injOn hin.1 hin'.2 e),
        fun e => d₃ (numberedOccurrence_injOn hin.2 hin'.1 e),
        fun e => d₄ (numberedOccurrence_injOn hin.2 hin'.2 e)⟩

variable (Γ) in
/-- The relabelling of instances by their numbers. -/
noncomputable def renumber (v : I × ℕ) : I × ℕ := (v.1, number Γ v)

theorem renumber_injOn : Set.InjOn (renumber Γ) Γ.instances := fun _ hv _ hw he =>
  number_injOn hv hw (congrArg Prod.snd he)

theorem image_renumber :
    Γ.instances.image (renumber Γ) = instancesOf (indexAt (toSequence Γ)) := by
  ext v'
  rw [Finset.mem_image, mem_instancesOf]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have ht : number Γ v < (toSequence Γ).instances.length := by
      rw [length_toSequence]
      exact number_lt hv
    refine ⟨⟨number Γ v, ht⟩, ?_⟩
    rw [indexAt_toSequence hv ht]
    rfl
  · rintro ⟨t, rfl⟩
    have ht : (t : ℕ) < Γ.instances.card := length_toSequence (Γ := Γ) ▸ t.2
    let w := Γ.instances.equivFin.symm ⟨t, ht⟩
    have hw : number Γ w = t := by
      rw [number_of_mem w.2, Subtype.coe_eta, Equiv.apply_symm_apply]
    refine ⟨w, w.2, ?_⟩
    have hidx := indexAt_toSequence (Γ := Γ) w.2 (by rw [hw]; exact t.2)
    have ht' : (⟨number Γ w, by rw [hw]; exact t.2⟩ : Fin (toSequence Γ).instances.length) = t :=
      Fin.ext hw
    rw [ht'] at hidx
    rw [renumber, hidx, hw]

theorem toOccurrence_liftOcc {o : (I × ℕ) × ℕ} :
    toOccurrence (liftOcc (renumber Γ) o) = numberedOccurrence Γ o := rfl

theorem eq_liftOcc_of_toOccurrence {o' o : (I × ℕ) × ℕ}
    (ho' : o' ∈ P.occurrences (instancesOf (indexAt (toSequence Γ)))) (ho : o.1 ∈ Γ.instances)
    (he : toOccurrence o' = numberedOccurrence Γ o) : o' = liftOcc (renumber Γ) o := by
  obtain ⟨t, ht, -⟩ := mem_occurrences_instancesOf.1 ho'
  have h₁ : (t : ℕ) = number Γ o.1 := by
    have := congrArg Occurrence.inst he
    rw [toOccurrence_inst, ht] at this
    exact this
  have h₂ : o'.2 = o.2 := congrArg Occurrence.pos he
  have hidx := indexAt_toSequence (Γ := Γ) ho (h₁ ▸ t.2)
  have ht' : (⟨number Γ o.1, h₁ ▸ t.2⟩ : Fin (toSequence Γ).instances.length) = t := Fin.ext h₁.symm
  rw [ht'] at hidx
  refine Prod.ext ?_ h₂
  rw [ht, hidx, h₁]
  rfl

theorem imagePairs_renumber :
    imagePairs (liftOcc (renumber Γ)) Γ.links = P.linksOf (toSequence Γ) := by
  ext Q'
  rw [mem_imagePairs, Family.mem_linksOf]
  have hocc : ∀ {o : (I × ℕ) × ℕ}, o ∈ P.occurrences Γ.instances →
      liftOcc (renumber Γ) o ∈ P.occurrences (instancesOf (indexAt (toSequence Γ))) := by
    intro o ho
    rw [← image_renumber, ← occurrences_image (α := renumber Γ) (fun _ _ => rfl)]
    exact Finset.mem_image_of_mem _ ho
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    have hin := Γ.mem_instances Q hQ
    obtain ⟨f, -, h₁, -⟩ := Γ.isMatching.isPair Q hQ
    obtain ⟨a, ha, has, -⟩ := literal_toSequence_of_head hin.1 h₁
    refine ⟨hocc (Γ.pairsIn Q hQ).1, hocc (Γ.pairsIn Q hQ).2, ?_, ?_⟩
    · rw [toOccurrence_liftOcc, toOccurrence_liftOcc]
      exact Or.inl (List.mem_map.2 ⟨Q, Finset.mem_toList.2 hQ, rfl⟩)
    · rw [toOccurrence_liftOcc, positiveAt_iff ha]
      exact has
  · rintro ⟨h₁, h₂, hl, hp⟩
    rcases hl with hl | hl
    · rw [toSequence_links, List.mem_map] at hl
      obtain ⟨Q, hQ, he⟩ := hl
      rw [Finset.mem_toList] at hQ
      have hin := Γ.mem_instances Q hQ
      exact ⟨Q, hQ, Prod.ext (eq_liftOcc_of_toOccurrence h₁ hin.1 (congrArg Prod.fst he).symm).symm
        (eq_liftOcc_of_toOccurrence h₂ hin.2 (congrArg Prod.snd he).symm).symm⟩
    · exfalso
      rw [toSequence_links, List.mem_map] at hl
      obtain ⟨Q, hQ, he⟩ := hl
      rw [Finset.mem_toList] at hQ
      have hin := Γ.mem_instances Q hQ
      obtain ⟨f, -, -, h₂'⟩ := Γ.isMatching.isPair Q hQ
      obtain ⟨b, hb, hbs, -⟩ := literal_toSequence_of_head hin.2 h₂'
      have he' : toOccurrence Q'.1 = numberedOccurrence Γ Q.2 := (congrArg Prod.snd he).symm
      rw [he', positiveAt_iff hb, hbs] at hp
      cases hp

variable (Γ) in
/-- **Round trip from a set.** Translating an interaction to a sequence and back gives an
isomorphic interaction. -/
noncomputable def isoOfSequence :
    Contraction.Interaction.Iso Γ (ofSequence (toSequence Γ) (linksMatch_toSequence Γ)) :=
  Contraction.Interaction.Iso.ofMap (renumber Γ) renumber_injOn (fun _ _ => rfl) image_renumber
    imagePairs_renumber

/-- **Round trip from a sequence.** Translating an interaction of the first paper whose links
match literals to a set and back gives an isomorphic interaction. -/
theorem isomorphic_toSequence_ofSequence {δ : TranscendentalSyntax.Interaction I}
    (h : LinksMatch P.clause (· ∈ A) δ) :
    TranscendentalSyntax.Interaction.Isomorphic δ (toSequence (ofSequence δ h)) :=
  (isomorphic_iff_ofSequence h (linksMatch_toSequence _)).2 ⟨isoOfSequence _⟩

theorem connected_toSequence_iff : ((toSequence Γ).instances ≠ [] ∧
    ∀ n < (toSequence Γ).instances.length, (toSequence Γ).Reaches 0 n) ↔ Γ.Connected :=
  (connected_ofSequence_iff (linksMatch_toSequence Γ)).symm.trans
    (isoOfSequence Γ).connected_iff

theorem solvable_toSequence_iff : (toSequence Γ).Solvable P.clause ↔ Γ.Solvable :=
  (solvable_ofSequence_iff (linksMatch_toSequence Γ)).symm.trans (isoOfSequence Γ).solvable_iff

theorem closed_toSequence_iff :
    (toSequence Γ).Complete P.clause (· ∈ A) .closed ↔ Γ.Closed :=
  (closed_ofSequence_iff (linksMatch_toSequence Γ)).symm.trans (isoOfSequence Γ).closed_iff

/-- **The paragraph after Definition 6.2**, from sets: an interaction is connected and solvable
exactly when its sequence is admissible on `A` and solvable. -/
theorem connected_solvable_iff_toSequence : Γ.Connected ∧ Γ.Solvable ↔
    (toSequence Γ).Admissible P.clause (· ∈ A) ∧ (toSequence Γ).Solvable P.clause := by
  rw [← (isoOfSequence Γ).connected_iff, ← (isoOfSequence Γ).solvable_iff]
  exact connected_solvable_ofSequence_iff (linksMatch_toSequence Γ)

theorem accepted_toSequence_iff : (toSequence Γ).Accepted P.clause (· ∈ A) .closed ↔
    Γ.Connected ∧ Γ.Solvable ∧ Γ.Closed := by
  rw [accepted_iff_ofSequence (linksMatch_toSequence Γ), (isoOfSequence Γ).connected_iff,
    (isoOfSequence Γ).solvable_iff, (isoOfSequence Γ).closed_iff]

theorem resolvent_toSequence [DecidableEq Symbol] (hs : Γ.Solvable) :
    Configuration.mk ((toSequence Γ).resolvent P.clause) = Γ.residual :=
  (residual_ofSequence (linksMatch_toSequence Γ) (solvable_toSequence_iff.2 hs)).symm.trans
    ((isoOfSequence Γ).residual_eq_of_solvable hs)

theorem indices_toSequence : ((toSequence Γ).instances : Multiset I) = Γ.indices :=
  (indices_ofSequence (linksMatch_toSequence Γ)).symm.trans (isoOfSequence Γ).indices_eq

theorem degree_toSequence : ((toSequence Γ).instances.map P.degree).sum = Γ.degree :=
  (degree_ofSequence (linksMatch_toSequence Γ)).symm.trans (isoOfSequence Γ).degree_eq

theorem weight_toSequence [CommMonoid k] :
    ((toSequence Γ).instances.map P.weight).prod = Γ.weight :=
  (weight_ofSequence (linksMatch_toSequence Γ)).symm.trans (isoOfSequence Γ).weight_eq

theorem autCard_toSequence : InstanceIso.autCard (toSequence Γ) = Γ.autCard :=
  (autCard_ofSequence (linksMatch_toSequence Γ)).symm.trans (isoOfSequence Γ).autCard_eq

/-- Isomorphisms of interactions, carried along isomorphisms at both ends. -/
def isoCongr {Δ Δ' : Contraction.Interaction P A} (f : Contraction.Interaction.Iso Γ Δ)
    (f' : Contraction.Interaction.Iso Γ' Δ') :
    Contraction.Interaction.Iso Γ Γ' ≃ Contraction.Interaction.Iso Δ Δ' where
  toFun g := f.symm.trans (g.trans f')
  invFun g := f.trans (g.trans f'.symm)
  left_inv g := Contraction.Interaction.Iso.ext (Equiv.ext fun _ => by
    simp [Contraction.Interaction.Iso.trans, Contraction.Interaction.Iso.symm])
  right_inv g := Contraction.Interaction.Iso.ext (Equiv.ext fun _ => by
    simp [Contraction.Interaction.Iso.trans, Contraction.Interaction.Iso.symm])

/-- **Isomorphisms**, from sets: the isomorphisms of two interactions are the isomorphisms on the
instances of their sequences. -/
noncomputable def isoEquivToSequence :
    Contraction.Interaction.Iso Γ Γ' ≃ InstanceIso (toSequence Γ) (toSequence Γ') :=
  (isoCongr (isoOfSequence Γ) (isoOfSequence Γ')).trans
    (isoEquiv (linksMatch_toSequence Γ) (linksMatch_toSequence Γ')).symm

end ToSequence

end Interaction

end Contraction
