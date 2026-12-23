import TranscendentalSyntax.Execution.Labelled.Union

/-!
# Same clauses and same counts of enriched objects, and the algebra of union

This module compares enriched objects, and proves that union is associative and commutative,
with the empty object as unit, up to reindexing.

* **Same clauses, same counts.** `EnrichedObject.SameClauses X Y`: each labelled clause of
  either object is a variant of a labelled clause of the other, and the two objects have the
  same obligations. `EnrichedObject.SameCounts X Y`: a bijection of the indices carries each
  labelled clause to a variant, and the two objects have the same obligations. Both are
  equivalences (`refl`, `symm`, `trans`), and the same counts give the same clauses
  (`EnrichedObject.SameCounts.sameClauses`). An isomorphism (`EnrichedObject.Isomorphic`), whose
  extra obligations are equal, gives the same counts (`EnrichedObject.Isomorphic.sameCounts`).
* **Union.** `EnrichedObject.union_comm`, `EnrichedObject.union_assoc`,
  `EnrichedObject.empty_union` and `EnrichedObject.union_empty` write `X ⊎ Y`, `(X ⊎ Y) ⊎ Z`,
  `∅ ⊎ X` and `X ⊎ ∅` as reindexings, along bijections, of `Y ⊎ X`, `X ⊎ (Y ⊎ Z)` and `X`.
  Reindexing along a bijection gives an isomorphic object (`EnrichedObject.Isomorphic.reindex`),
  so union is commutative, associative and unital up to isomorphism
  (`EnrichedObject.isomorphic_union_comm`, `EnrichedObject.isomorphic_union_assoc`,
  `EnrichedObject.isomorphic_empty_union`, `EnrichedObject.isomorphic_union_empty`).
* **Hiding along a bijection of indices.** Hiding a reindexing along a bijection gives an
  object isomorphic to the hiding (`EnrichedObject.hide_reindex_isomorphic`): the classes
  correspond by reindexing, with variant residuals, and the obligations are the same.

Source: the paper's Definition `def:ctx-equiv`, item 3: `SameClauses` is its `≈_set` and
`SameCounts` its `≈`; and its Theorem `thm:algebra`, item (i), which its appendix of Lean
declarations does not list. Deviations: the paper's isomorphism of labelled stars may rename
each label; here labels are kept, as in `LabelledClause.Variant`. The paper asks for the same
obligations up to templates that are inert for the private symbols; here the obligations are
the same. Both relations are therefore finer than the paper's.
-/

namespace TranscendentalSyntax

universe u v

variable {Symbol : Type v}

namespace EnrichedObject

variable {ι κ ζ : Type u}

/-! ## Same clauses and same counts -/

/-- Two enriched objects have the *same obligations*. -/
def SameObligations (X : EnrichedObject ι Symbol) (Y : EnrichedObject κ Symbol) : Prop :=
  ∀ a, X.Obligation a ↔ Y.Obligation a

/-- The *same clauses* (the paper's `≈_set`, Definition `def:ctx-equiv`, item 3): each labelled
clause of either object is a variant of a labelled clause of the other, and the objects have
the same obligations. -/
def SameClauses (X : EnrichedObject ι Symbol) (Y : EnrichedObject κ Symbol) : Prop :=
  (∀ i, ∃ j, LabelledClause.Variant (X.clauses i) (Y.clauses j)) ∧
    (∀ j, ∃ i, LabelledClause.Variant (X.clauses i) (Y.clauses j)) ∧ X.SameObligations Y

/-- The *same counts* (the paper's `≈`, Definition `def:ctx-equiv`, item 3): a bijection of the
indices carries each labelled clause to a variant, and the objects have the same
obligations. -/
def SameCounts (X : EnrichedObject ι Symbol) (Y : EnrichedObject κ Symbol) : Prop :=
  ∃ f : ι → κ, Function.Injective f ∧ Function.Surjective f ∧
    (∀ i, LabelledClause.Variant (X.clauses i) (Y.clauses (f i))) ∧ X.SameObligations Y

variable {X : EnrichedObject ι Symbol} {Y : EnrichedObject κ Symbol}
  {Z : EnrichedObject ζ Symbol}

/-- If each labelled clause of `X` is a variant of one of `Y`, each label of `X` is a label of
`Y`. -/
theorem isLabel_of_variant (h : ∀ i, ∃ j, LabelledClause.Variant (X.clauses i) (Y.clauses j))
    {a : Literal Symbol} (ha : X.IsLabel a) : Y.IsLabel a := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := h i
  exact ⟨j, hj.1.labels.subset hi⟩

namespace SameObligations

theorem refl (X : EnrichedObject ι Symbol) : X.SameObligations X :=
  fun _ => Iff.rfl

theorem symm (h : X.SameObligations Y) : Y.SameObligations X :=
  fun a => (h a).symm

theorem trans (h : X.SameObligations Y) (h' : Y.SameObligations Z) : X.SameObligations Z :=
  fun a => (h a).trans (h' a)

end SameObligations

namespace SameClauses

theorem refl (X : EnrichedObject ι Symbol) : X.SameClauses X :=
  ⟨fun i => ⟨i, LabelledClause.Variant.refl _⟩, fun i => ⟨i, LabelledClause.Variant.refl _⟩,
    SameObligations.refl X⟩

theorem symm (h : X.SameClauses Y) : Y.SameClauses X :=
  ⟨fun j => (h.2.1 j).imp fun _ hv => hv.symm, fun i => (h.1 i).imp fun _ hv => hv.symm,
    h.2.2.symm⟩

theorem trans (h : X.SameClauses Y) (h' : Y.SameClauses Z) : X.SameClauses Z := by
  refine ⟨fun i => ?_, fun k => ?_, h.2.2.trans h'.2.2⟩
  · obtain ⟨j, hj⟩ := h.1 i
    obtain ⟨k, hk⟩ := h'.1 j
    exact ⟨k, hj.trans hk⟩
  · obtain ⟨j, hj⟩ := h'.2.1 k
    obtain ⟨i, hi⟩ := h.2.1 j
    exact ⟨i, hi.trans hj⟩

end SameClauses

namespace SameCounts

theorem refl (X : EnrichedObject ι Symbol) : X.SameCounts X :=
  ⟨id, fun _ _ h => h, fun i => ⟨i, rfl⟩, fun _ => LabelledClause.Variant.refl _,
    SameObligations.refl X⟩

theorem symm (h : X.SameCounts Y) : Y.SameCounts X := by
  obtain ⟨f, hinj, hsurj, hv, ho⟩ := h
  have hfg : ∀ j, f (Classical.choose (hsurj j)) = j := fun j => Classical.choose_spec (hsurj j)
  refine ⟨fun j => Classical.choose (hsurj j), fun j j' hjj => ?_, fun i => ⟨f i, hinj ?_⟩,
    fun j => ?_, ho.symm⟩
  · rw [← hfg j, ← hfg j']
    exact congrArg f hjj
  · exact hfg (f i)
  · have := hv (Classical.choose (hsurj j))
    rw [hfg] at this
    exact this.symm

theorem trans (h : X.SameCounts Y) (h' : Y.SameCounts Z) : X.SameCounts Z := by
  obtain ⟨f, hinj, hsurj, hv, ho⟩ := h
  obtain ⟨f', hinj', hsurj', hv', ho'⟩ := h'
  refine ⟨fun i => f' (f i), fun i i' hii => hinj (hinj' hii), fun k => ?_,
    fun i => (hv i).trans (hv' (f i)), ho.trans ho'⟩
  obtain ⟨j, rfl⟩ := hsurj' k
  obtain ⟨i, rfl⟩ := hsurj j
  exact ⟨i, rfl⟩

/-- The same counts give the same clauses. -/
theorem sameClauses (h : X.SameCounts Y) : X.SameClauses Y := by
  obtain ⟨f, -, hsurj, hv, ho⟩ := h
  refine ⟨fun i => ⟨f i, hv i⟩, fun j => ?_, ho⟩
  obtain ⟨i, rfl⟩ := hsurj j
  exact ⟨i, hv i⟩

end SameCounts

namespace Isomorphic

theorem refl (X : EnrichedObject ι Symbol) : X.Isomorphic X :=
  ⟨id, fun _ _ h => h, fun i => ⟨i, rfl⟩, fun _ => LabelledClause.Variant.refl _,
    fun _ => Iff.rfl⟩

theorem symm (h : X.Isomorphic Y) : Y.Isomorphic X := by
  obtain ⟨f, hinj, hsurj, hv, hs⟩ := h
  have hfg : ∀ j, f (Classical.choose (hsurj j)) = j := fun j => Classical.choose_spec (hsurj j)
  refine ⟨fun j => Classical.choose (hsurj j), fun j j' hjj => ?_, fun i => ⟨f i, hinj ?_⟩,
    fun j => ?_, fun a => (hs a).symm⟩
  · rw [← hfg j, ← hfg j']
    exact congrArg f hjj
  · exact hfg (f i)
  · have := hv (Classical.choose (hsurj j))
    rw [hfg] at this
    exact this.symm

theorem trans (h : X.Isomorphic Y) (h' : Y.Isomorphic Z) : X.Isomorphic Z := by
  obtain ⟨f, hinj, hsurj, hv, hs⟩ := h
  obtain ⟨f', hinj', hsurj', hv', hs'⟩ := h'
  refine ⟨fun i => f' (f i), fun i i' hii => hinj (hinj' hii), fun k => ?_,
    fun i => (hv i).trans (hv' (f i)), fun a => (hs a).trans (hs' a)⟩
  obtain ⟨j, rfl⟩ := hsurj' k
  obtain ⟨i, rfl⟩ := hsurj j
  exact ⟨i, rfl⟩

/-- Isomorphic objects have the same counts: equal extra obligations and labels carried to
variants give the same obligations. -/
theorem sameCounts (h : X.Isomorphic Y) : X.SameCounts Y := by
  obtain ⟨f, hinj, hsurj, hv, hs⟩ := h
  refine ⟨f, hinj, hsurj, hv, fun a => ?_⟩
  have hXY : ∀ i, ∃ j, LabelledClause.Variant (X.clauses i) (Y.clauses j) := fun i => ⟨f i, hv i⟩
  have hYX : ∀ j, ∃ i, LabelledClause.Variant (Y.clauses j) (X.clauses i) := fun j => by
    obtain ⟨i, rfl⟩ := hsurj j
    exact ⟨i, (hv i).symm⟩
  exact or_congr ⟨isLabel_of_variant hXY, isLabel_of_variant hYX⟩ (hs a)

/-- Reindexing along a bijection gives an isomorphic object. -/
theorem reindex {X : EnrichedObject κ Symbol} {f : ι → κ} {g : κ → ι} (hfg : ∀ k, f (g k) = k)
    (hgf : ∀ i, g (f i) = i) : (X.reindex f).Isomorphic X := by
  refine ⟨f, fun i i' h => ?_, fun k => ⟨g k, hfg k⟩, fun _ => LabelledClause.Variant.refl _,
    fun _ => Iff.rfl⟩
  rw [← hgf i, ← hgf i', h]

end Isomorphic

/-! ## The algebra of union -/

/-- The *empty* enriched object: no clauses and no extra obligation, the unit of union. -/
def empty : EnrichedObject PEmpty.{u + 1} Symbol where
  clauses := PEmpty.elim
  extraObligations _ := False

/-- The bijection `(ι ⊕ κ) ⊕ ζ → ι ⊕ (κ ⊕ ζ)` that regroups a union of three. -/
def sumAssoc : (ι ⊕ κ) ⊕ ζ → ι ⊕ (κ ⊕ ζ) :=
  Sum.elim (Sum.elim Sum.inl fun k => Sum.inr (Sum.inl k)) fun z => Sum.inr (Sum.inr z)

/-- The inverse of `sumAssoc`. -/
def sumAssocInv : ι ⊕ (κ ⊕ ζ) → (ι ⊕ κ) ⊕ ζ :=
  Sum.elim (fun i => Sum.inl (Sum.inl i)) (Sum.elim (fun k => Sum.inl (Sum.inr k)) Sum.inr)

theorem sumAssoc_sumAssocInv (s : ι ⊕ (κ ⊕ ζ)) : sumAssoc (sumAssocInv s) = s := by
  rcases s with i | k | z <;> rfl

theorem sumAssocInv_sumAssoc (s : (ι ⊕ κ) ⊕ ζ) : sumAssocInv (sumAssoc s) = s := by
  rcases s with (i | k) | z <;> rfl

theorem swap_swap (s : ι ⊕ κ) : Sum.swap (Sum.swap s) = s := by
  cases s <;> rfl

variable (X : EnrichedObject ι Symbol) (Y : EnrichedObject κ Symbol)
  (Z : EnrichedObject ζ Symbol)

/-- **Union is commutative** up to reindexing (the paper's Theorem `thm:algebra`, item (i)):
`X ⊎ Y` is `Y ⊎ X` read along the swap of the two parts. -/
theorem union_comm : X.union Y = (Y.union X).reindex Sum.swap := by
  apply ext
  · funext s
    cases s <;> rfl
  · funext a
    exact propext Or.comm

/-- **Union is associative** up to reindexing (the paper's Theorem `thm:algebra`, item (i)):
`(X ⊎ Y) ⊎ Z` is `X ⊎ (Y ⊎ Z)` read along `sumAssoc`. -/
theorem union_assoc : (X.union Y).union Z = (X.union (Y.union Z)).reindex sumAssoc := by
  apply ext
  · funext s
    rcases s with (i | k) | z <;> rfl
  · funext a
    exact propext or_assoc

/-- **The empty object is a unit on the left** (the paper's Theorem `thm:algebra`, item (i)):
`∅ ⊎ X` is `X` read along the bijection that is the identity on the indices of `X`. -/
theorem empty_union : (empty.union X : EnrichedObject (PEmpty ⊕ ι) Symbol) =
    X.reindex (Sum.elim PEmpty.elim id) := by
  apply ext
  · funext s
    rcases s with e | i
    · exact e.elim
    · rfl
  · funext a
    exact false_or _

/-- **The empty object is a unit on the right** (the paper's Theorem `thm:algebra`, item (i)). -/
theorem union_empty : (X.union empty : EnrichedObject (ι ⊕ PEmpty) Symbol) =
    X.reindex (Sum.elim id PEmpty.elim) := by
  apply ext
  · funext s
    rcases s with i | e
    · rfl
    · exact e.elim
  · funext a
    exact or_false _

theorem isomorphic_union_comm : (X.union Y).Isomorphic (Y.union X) := by
  rw [union_comm X Y]
  exact Isomorphic.reindex swap_swap swap_swap

theorem isomorphic_union_assoc : ((X.union Y).union Z).Isomorphic (X.union (Y.union Z)) := by
  rw [union_assoc X Y Z]
  exact Isomorphic.reindex sumAssoc_sumAssocInv sumAssocInv_sumAssoc

theorem isomorphic_empty_union :
    (empty.union X : EnrichedObject (PEmpty ⊕ ι) Symbol).Isomorphic X := by
  rw [empty_union X]
  refine Isomorphic.reindex (g := Sum.inr) (fun _ => rfl) fun s => ?_
  rcases s with e | i
  · exact e.elim
  · rfl

theorem isomorphic_union_empty :
    (X.union empty : EnrichedObject (ι ⊕ PEmpty) Symbol).Isomorphic X := by
  rw [union_empty X]
  refine Isomorphic.reindex (g := Sum.inl) (fun _ => rfl) fun s => ?_
  rcases s with i | e
  · rfl
  · exact e.elim

/-! ## Hiding along a bijection of indices -/

/-- **Hiding along a bijection of indices.** Hiding `X.reindex f`, for a bijection `f`, gives an
object isomorphic to `Hide_A(X)`: the classes correspond by reindexing
(`EnrichedObject.reindexClass`), with variant residuals, and reindexing keeps the
obligations. -/
theorem hide_reindex_isomorphic [DecidableEq Symbol] {X : EnrichedObject κ Symbol} {f : ι → κ}
    {g : κ → ι} (hfg : ∀ k, f (g k) = k) (hgf : ∀ i, g (f i) = i) (A : Symbol → Prop) :
    ((X.reindex f).hide A).Isomorphic (X.hide A) :=
  ⟨reindexClass hfg A, reindexClass_injective hfg hgf A, reindexClass_surjective hfg A,
    residual_reindexClass hfg, fun _ => obligation_reindex hfg⟩

end EnrichedObject

end TranscendentalSyntax
