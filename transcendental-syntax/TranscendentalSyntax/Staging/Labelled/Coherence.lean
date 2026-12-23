import TranscendentalSyntax.Staging.Labelled.Adequacy
import TranscendentalSyntax.Staging.Labelled.Algebra
import TranscendentalSyntax.Staging.Labelled.Fibres
import TranscendentalSyntax.Execution.Labelled.Objects

/-!
# Hiding twice, composition and idempotence

This module proves items (i), (iii), (v) and (vi) of the paper's Theorem `thm:algebra`: hiding
twice (item (iii)) and the associativity of composition (item (v)), each in the reading `≈_set`
(`EnrichedObject.SameClauses`), and in the reading `≈` (`EnrichedObject.SameCounts`) under
rigidity, item (v) also against contexts, the idempotence of hiding (item (vi)) in the reading
`≈`, and item (i) against contexts.

* **Labels not required.** The labels of an object are *not required* on the symbols `A` when
  none of them is required on `A`: none with a symbol of `A` is complementary to an obligation
  (`EnrichedObject.LabelsNotRequired`). The labels of a hiding `Hide_A(X)` are not required on
  `A`, since they are the labels of unlinked occurrences of complete representatives
  (`EnrichedObject.labelsNotRequired_hide`), and so are those of `W ⊎ Hide_A(X)` when no symbol
  of `A` occurs in `W` (`EnrichedObject.LabelsNotRequired.union`). So are those of the enriched
  execution `Exh_P(Ψ)` of a module on `P` (`EnrichedObject.labelsNotRequired_ofModule`).
* **Changing the selection.** Over an object whose labels are not required on `A`, no admissible
  interaction links a symbol of `A`, and the interactions accepted on `A ∪ D` are those accepted
  on `D` (`EnrichedObject.accepted_or_iff`). So hiding `A ∪ D` and hiding `D` give isomorphic
  objects (`EnrichedObject.hide_or_isomorphic`).
* **Hiding twice, on sets.** When no symbol of `A` occurs in `W`, `Hide_D(W ⊎ Hide_A(X))` and
  `Hide_{A∪D}(W ⊎ X)` have the same clauses (`EnrichedObject.hide_union_hide_sameClauses`): by
  the change of selection and the map `q` of hiding adequacy on `A ∪ D`, which is onto and keeps
  labelled residuals (Theorem `thm:HA`, item 1). With `W` empty,
  `Hide_D(Hide_A(X)) ≈_set Hide_{A∪D}(X) ≈_set Hide_A(Hide_D(X))`
  (`EnrichedObject.hide_hide_sameClauses`, `EnrichedObject.hide_or_sameClauses_hide_hide`).
* **Associativity of composition, on sets.** With `X ;_A Y := Hide_A(X ⊎ Y)`
  (`EnrichedObject.compose`), when no symbol of `A` occurs in `Z` and none of `D` in `X`,
  `(X ;_A Y) ;_D Z ≈_set X ;_A (Y ;_D Z)` (`EnrichedObject.compose_assoc_sameClauses`): both are
  `≈_set` to `Hide_{A∪D}` of the union of the three, read along a bijection of indices.
* **Counts under rigidity.** When every self-isomorphism of the representative of every class
  of `X` for `A` fixes its unlinked occurrences with a symbol of `D` (`Rig_pub(A, D)`), the map
  `q` is injective (`EnrichedObject.expansionClass_injective_of_rigidPub`), so the relations of
  hiding twice hold in the reading `≈` (`EnrichedObject.hide_union_hide_sameCounts`,
  `EnrichedObject.hide_hide_sameCounts`), and so does associativity when `X ⊎ Y` satisfies
  `Rig_pub(A, D)` and `Y ⊎ Z` satisfies `Rig_pub(D, A)`
  (`EnrichedObject.compose_assoc_sameCounts`).
* **Idempotence.** Over an object whose labels are not required on `A`, the accepted
  interactions on `A` are the single instances, each a class of its own, with its clause as
  residual up to variants. So `Y ≈ Hide_A(Y)` (`EnrichedObject.sameCounts_hide`), and in
  particular `Hide_A(Hide_A(X))` is isomorphic to `Hide_A(X)`, with the same extra obligations
  (`EnrichedObject.hide_hide_self`), and `Hide_P(Exh_P(Ψ)) ≈ Exh_P(Ψ)`
  (`EnrichedObject.hide_ofModule_sameCounts`).
* **Against contexts.** Reindexing along a bijection keeps the counts against every context
  (`EnrichedObject.contextEquivN_reindex`), so union is commutative, associative and unital
  for `≡N` (`EnrichedObject.contextEquivN_union_comm`, `EnrichedObject.contextEquivN_union_assoc`,
  `EnrichedObject.contextEquivN_empty_union`). Hiding symbols that the contexts avoid keeps the
  resolvents (`EnrichedObject.contextEquivE_hide`, from Theorem `thm:HA`, item 1), so
  `(X ;_A Y) ;_D Z ≡E X ;_A (Y ;_D Z)` for `A ∪ D` under the hypotheses of item (v)
  (`EnrichedObject.compose_assoc_contextEquivE`).

Source: the paper's Theorem `thm:algebra`, items (i), (iii), (v) and (vi), and Proposition
`prop:coherence`, its "in particular" clause on counts; the paper's appendix of Lean
declarations lists none of them. The paper assumes `A` and `D` disjoint in items (iii) and (v);
the proofs here do not use it. Selections are sets of symbols, read with both signs, so they are
closed under `op`. The readings `≈_set` and `≈` here are finer than the paper's
(`Execution/Labelled/Objects.lean`). The paper's rigidity condition for item (v) is on the
classes of `X ⊎ Y ⊎ Z`; here it is on those of `X ⊎ Y` for `A` and of `Y ⊎ Z` for `D`, which
are among them when no symbol of `A` occurs in `Z` and none of `D` in `X`. Not proved here:
item (iv), staging, which compares extra obligations up to inert literals; the equivalence of
Proposition `prop:coherence` between `≈` and the injectivity of `q` over each labelled residual,
up to variants, that finitely many classes have; and the general step from `≈_set` to `≡E` and
from `≈` to `≡N` (the paragraph after Definition `def:ctx-equiv`), which needs labelled clauses
to be renamings of their variants.
-/

namespace TranscendentalSyntax

universe u v

variable {Symbol : Type v}

namespace EnrichedObject

variable {ι κ ζ : Type u}

/-! ## Labels not required -/

/-- The labels of an object are *not required* on the symbols `A` when none of them is required
on `A`: no label with a symbol of `A` is complementary to an obligation. -/
def LabelsNotRequired (Y : EnrichedObject ι Symbol) (A : Symbol → Prop) : Prop :=
  ∀ b, Y.IsLabel b → ¬ Y.Required A b

/-- The literal label at an occurrence is a label of the object. -/
theorem isLabel_of_literal_labels {Y : EnrichedObject ι Symbol} {δ : Interaction ι}
    {o : Occurrence} {b : Literal Symbol} (h : δ.literal Y.labels o = some b) : Y.IsLabel b := by
  obtain ⟨i, -, hi⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp h)
  exact ⟨i, List.mem_of_getElem? hi⟩

variable [DecidableEq Symbol]

/-- The labels of a hiding are labels of unlinked occurrences of the representatives. -/
theorem exists_unlinked_of_isLabel_hide {X : EnrichedObject ι Symbol} {A : Symbol → Prop}
    {b : Literal Symbol} (h : (X.hide A).IsLabel b) :
    ∃ c u, u ∈ (EnrichedExecution.rep X A c).unlinked X.values ∧
      (EnrichedExecution.rep X A c).item X.labels u = some (.literal b) := by
  obtain ⟨c, hc⟩ := h
  have hc' : Item.literal b ∈ (X.residualWith (EnrichedExecution.rep X A c)
      (((EnrichedExecution.rep X A c).unifier X.values).getD Term.var)).labels := hc
  rw [labels_residualWith, List.mem_filterMap] at hc'
  obtain ⟨u, hu, hub⟩ := hc'
  exact ⟨c, u, hu, hub⟩

/-- **The labels of `Hide_A(X)` are not required on `A`.** They are labels of unlinked
occurrences of complete representatives, and hiding keeps the obligations. -/
theorem labelsNotRequired_hide (X : EnrichedObject ι Symbol) (A : Symbol → Prop) :
    (X.hide A).LabelsNotRequired A := by
  rintro b hb ⟨hA, b', hb', hbb⟩
  obtain ⟨c, u, hu, hub⟩ := exists_unlinked_of_isLabel_hide hb
  exact (Interaction.mem_unlinked.mp hu).2
    ((EnrichedExecution.rep_accepted X A c).complete u b (Interaction.literal_eq_some.mpr hub)
      ⟨hA, b', obligation_hide.mp hb', hbb⟩)

omit [DecidableEq Symbol] in
/-- A union with an object in which no symbol of `A` occurs keeps its labels not required on `A`. -/
theorem LabelsNotRequired.union {W : EnrichedObject κ Symbol} {Y : EnrichedObject ι Symbol}
    {A : Symbol → Prop} (hW : W.Avoids A) (hY : Y.LabelsNotRequired A) :
    (W.union Y).LabelsNotRequired A := by
  rintro b hb ⟨hA, b', hb', hbb⟩
  rcases isLabel_union.mp hb with hWb | hYb
  · exact hW b (Or.inl hWb) hA
  · rcases obligation_union.mp hb' with hWb' | hYb'
    · exact hW b' hWb' (hbb.2.1 ▸ hA)
    · exact hY b hYb ⟨hA, b', hYb', hbb⟩

/-! ## Changing the selection -/

variable {Y : EnrichedObject ι Symbol} {A D : Symbol → Prop}

omit [DecidableEq Symbol] in
theorem required_or_iff (hY : Y.LabelsNotRequired A) {b : Literal Symbol} (hb : Y.IsLabel b) :
    Y.Required (fun s => A s ∨ D s) b ↔ Y.Required D b := by
  constructor
  · rintro ⟨hAD, hrest⟩
    refine ⟨hAD.resolve_left fun hA => hY b hb ⟨hA, hrest⟩, hrest⟩
  · rintro ⟨hD, hrest⟩
    exact ⟨Or.inr hD, hrest⟩

omit [DecidableEq Symbol] in
/-- Over an object whose labels are not required on `A`, no admissible interaction links a symbol
of `A`, so admissibility on `A ∪ D` is admissibility on `D`. -/
theorem admissible_or_iff (hY : Y.LabelsNotRequired A) {δ : Interaction ι} :
    δ.Admissible Y.values (fun s => A s ∨ D s) ↔ δ.Admissible Y.values D := by
  constructor
  · intro h
    refine ⟨h.nonempty, fun l hl => ?_, h.disjoint, h.connected⟩
    obtain ⟨a, a', ha, ha', hAD, haa⟩ := h.complementary l hl
    refine ⟨a, a', ha, ha', hAD.resolve_left fun hA => ?_, haa⟩
    obtain ⟨b, σ, hb, rfl⟩ := literal_labels_of_values ha
    obtain ⟨b', σ', hb', rfl⟩ := literal_labels_of_values ha'
    exact hY b (isLabel_of_literal_labels hb)
      ⟨hA, b', Or.inl (isLabel_of_literal_labels hb'), Literal.Complementary.of_subst haa⟩
  · intro h
    refine ⟨h.nonempty, fun l hl => ?_, h.disjoint, h.connected⟩
    obtain ⟨a, a', ha, ha', hD, haa⟩ := h.complementary l hl
    exact ⟨a, a', ha, ha', Or.inr hD, haa⟩

omit [DecidableEq Symbol] in
/-- **Changing the selection.** Over an object whose labels are not required on `A`, an
interaction is accepted on `A ∪ D` exactly when it is accepted on `D`. -/
theorem accepted_or_iff (hY : Y.LabelsNotRequired A) {δ : Interaction ι} :
    Y.Accepted (fun s => A s ∨ D s) δ ↔ Y.Accepted D δ := by
  constructor
  · intro h
    refine ⟨(admissible_or_iff hY).mp h.admissible, h.solvable, fun o b hb hl => ?_⟩
    exact h.complete o b hb ((required_or_iff hY (isLabel_of_literal_labels hb)).mpr hl)
  · intro h
    refine ⟨(admissible_or_iff hY).mpr h.admissible, h.solvable, fun o b hb hl => ?_⟩
    exact h.complete o b hb ((required_or_iff hY (isLabel_of_literal_labels hb)).mp hl)

/-- Two selections that accept the same interactions give isomorphic hidings: the classes are the
same, the residuals agree up to variants, and both take the obligations as extra obligations. -/
theorem hide_isomorphic_of_accepted_iff {A' : Symbol → Prop}
    (h : ∀ δ, Y.Accepted A δ ↔ Y.Accepted A' δ) : (Y.hide A).Isomorphic (Y.hide A') := by
  let f : EnrichedExecution Y A → EnrichedExecution Y A' :=
    Quotient.lift (fun δ => EnrichedExecution.mk Y A' δ.1 ((h δ.1).mp δ.2))
      fun δ δ' (e : Interaction.Isomorphic δ.1 δ'.1) => Quotient.sound e
  have hf : ∀ δ (hδ : Y.Accepted A δ),
      f (EnrichedExecution.mk Y A δ hδ) = EnrichedExecution.mk Y A' δ ((h δ).mp hδ) :=
    fun _ _ => rfl
  refine ⟨f, fun c c' hcc => ?_, fun d => ?_, fun c => ?_, fun _ => Iff.rfl⟩
  · obtain ⟨δ, hδ, rfl⟩ := EnrichedExecution.exists_mk Y A c
    obtain ⟨δ', hδ', rfl⟩ := EnrichedExecution.exists_mk Y A c'
    rw [hf, hf, EnrichedExecution.mk_eq_mk] at hcc
    exact (EnrichedExecution.mk_eq_mk Y A).mpr hcc
  · obtain ⟨δ, hδ, rfl⟩ := EnrichedExecution.exists_mk Y A' d
    exact ⟨EnrichedExecution.mk Y A δ ((h δ).mpr hδ), hf _ _⟩
  · obtain ⟨δ, hδ, rfl⟩ := EnrichedExecution.exists_mk Y A c
    rw [hf]
    exact (EnrichedExecution.residual_mk Y A δ hδ).symm.trans
      (EnrichedExecution.residual_mk Y A' δ _)

/-- Over an object whose labels are not required on `A`, hiding `A ∪ D` and hiding `D` give
isomorphic objects. -/
theorem hide_or_isomorphic (hY : Y.LabelsNotRequired A) (D : Symbol → Prop) :
    (Y.hide fun s => A s ∨ D s).Isomorphic (Y.hide D) :=
  hide_isomorphic_of_accepted_iff fun _ => accepted_or_iff hY

/-! ## Hiding twice -/

/-- **Hiding twice, with a context, on sets.** When no symbol of `A` occurs in `W`,
`Hide_D(W ⊎ Hide_A(X))` and `Hide_{A∪D}(W ⊎ X)` have the same clauses. The classes of
`W ⊎ Hide_A(X)` on `D` are its classes on `A ∪ D` (`EnrichedObject.hide_or_isomorphic`), and the
map `q` of hiding adequacy on `A ∪ D` sends them onto the classes of `W ⊎ X`, keeping labelled
residuals (the paper's Theorem `thm:HA`, item 1). Hiding keeps the obligations. -/
theorem hide_union_hide_sameClauses (X : EnrichedObject ι Symbol) {W : EnrichedObject κ Symbol}
    (hW : W.Avoids A) (D : Symbol → Prop) :
    ((W.union (X.hide A)).hide D).SameClauses ((W.union X).hide fun s => A s ∨ D s) := by
  have hiso := hide_or_isomorphic ((labelsNotRequired_hide X A).union hW) D
  have hAB : ∀ s, A s → A s ∨ D s := fun _ h => Or.inl h
  have hq : ((W.union (X.hide A)).hide fun s => A s ∨ D s).SameClauses
      ((W.union X).hide fun s => A s ∨ D s) := by
    refine ⟨fun c => ⟨expansionClass X A W _ hAB c, (residual_expansionClass hAB c).symm⟩,
      fun d => ?_, fun a => ?_⟩
    · obtain ⟨c, rfl⟩ := expansionClass_surjective hAB hW d
      exact ⟨c, (residual_expansionClass hAB c).symm⟩
    · exact obligation_hide.trans ((obligation_union_hide X A).trans obligation_hide.symm)
  exact hiso.symm.sameCounts.sameClauses.trans hq

omit [DecidableEq Symbol] in
/-- No symbol occurs in the empty object. -/
theorem avoids_empty (P : Symbol → Prop) : (empty : EnrichedObject PEmpty.{u + 1} Symbol).Avoids P := by
  rintro a (⟨e, -⟩ | h)
  · exact e.elim
  · exact h.elim

/-- Hiding `∅ ⊎ Y` gives an object isomorphic to hiding `Y`. -/
theorem hide_empty_union_isomorphic (Y : EnrichedObject ι Symbol) (A : Symbol → Prop) :
    ((empty.union Y : EnrichedObject (PEmpty ⊕ ι) Symbol).hide A).Isomorphic (Y.hide A) := by
  rw [empty_union Y]
  refine hide_reindex_isomorphic (g := Sum.inr) (fun _ => rfl) (fun s => ?_) A
  rcases s with e | i
  · exact e.elim
  · rfl

/-- **Hiding twice, on sets** (the paper's Theorem `thm:algebra`, item (iii), and Proposition
`prop:coherence`, on sets): `Hide_D(Hide_A(X))` and `Hide_{A∪D}(X)` have the same clauses, and
the same obligations. `A` and `D` need not be disjoint. -/
theorem hide_hide_sameClauses (X : EnrichedObject ι Symbol) (A D : Symbol → Prop) :
    ((X.hide A).hide D).SameClauses (X.hide fun s => A s ∨ D s) :=
  (hide_empty_union_isomorphic (X.hide A) D).symm.sameCounts.sameClauses.trans
    ((hide_union_hide_sameClauses X (avoids_empty A) D).trans
      (hide_empty_union_isomorphic X _).sameCounts.sameClauses)

/-- **Hiding twice in the other order** (the paper's Theorem `thm:algebra`, item (iii)):
`Hide_{A∪D}(X)` and `Hide_A(Hide_D(X))` have the same clauses. -/
theorem hide_or_sameClauses_hide_hide (X : EnrichedObject ι Symbol) (A D : Symbol → Prop) :
    (X.hide fun s => A s ∨ D s).SameClauses ((X.hide D).hide A) := by
  have h : (fun s => A s ∨ D s) = fun s => D s ∨ A s := funext fun _ => propext Or.comm
  rw [h]
  exact (hide_hide_sameClauses X D A).symm

/-! ## Composition -/

/-- The *composition* `X ;_A Y := Hide_A(X ⊎ Y)` (the paper's Definition `def:hiding`,
item 3). -/
noncomputable def compose (X : EnrichedObject ι Symbol) (A : Symbol → Prop)
    (Y : EnrichedObject κ Symbol) : EnrichedObject (EnrichedExecution (X.union Y) A) Symbol :=
  (X.union Y).hide A

/-- The left side of associativity: `Hide_A(X ⊎ Y) ⊎ Z` swapped to `Z ⊎ Hide_A(X ⊎ Y)`. -/
private theorem compose_compose_isomorphic (X : EnrichedObject ι Symbol)
    (Y : EnrichedObject κ Symbol) (Z : EnrichedObject ζ Symbol) (A D : Symbol → Prop) :
    ((X.compose A Y).compose D Z).Isomorphic ((Z.union ((X.union Y).hide A)).hide D) := by
  show ((((X.union Y).hide A).union Z).hide D).Isomorphic _
  rw [union_comm ((X.union Y).hide A) Z]
  exact hide_reindex_isomorphic swap_swap swap_swap D

/-- The two unions of associativity differ by a bijection of indices, and `A ∪ D = D ∪ A`. -/
private theorem hide_union_union_isomorphic (X : EnrichedObject ι Symbol)
    (Y : EnrichedObject κ Symbol) (Z : EnrichedObject ζ Symbol) (A D : Symbol → Prop) :
    ((Z.union (X.union Y)).hide fun s => A s ∨ D s).Isomorphic
      ((X.union (Y.union Z)).hide fun s => D s ∨ A s) := by
  have hsel : (fun s => A s ∨ D s) = fun s => D s ∨ A s := funext fun _ => propext Or.comm
  have hre : Z.union (X.union Y) =
      (X.union (Y.union Z)).reindex fun s => sumAssoc (Sum.swap s) := by
    rw [union_comm Z, union_assoc]
    rfl
  rw [hsel, hre]
  refine hide_reindex_isomorphic (g := fun s => Sum.swap (sumAssocInv s)) (fun s => ?_)
    (fun s => ?_) _
  · rw [swap_swap, sumAssoc_sumAssocInv]
  · rw [sumAssocInv_sumAssoc, swap_swap]

/-- **Associativity of composition, on sets** (the paper's Theorem `thm:algebra`, item (v), on
sets). When no symbol of `A` occurs in `Z` and none of `D` in `X`, `(X ;_A Y) ;_D Z` and
`X ;_A (Y ;_D Z)` have the same clauses. Both have the same clauses as `Hide_{A∪D}` of the
union of the three, by hiding twice with a context, and the two unions differ by a bijection
of indices. `A` and `D` need not be disjoint. -/
theorem compose_assoc_sameClauses (X : EnrichedObject ι Symbol) (Y : EnrichedObject κ Symbol)
    (Z : EnrichedObject ζ Symbol) (hZ : Z.Avoids A) (hX : X.Avoids D) :
    ((X.compose A Y).compose D Z).SameClauses (X.compose A (Y.compose D Z)) :=
  (compose_compose_isomorphic X Y Z A D).sameCounts.sameClauses.trans
    ((hide_union_hide_sameClauses (X.union Y) hZ D).trans
      ((hide_union_union_isomorphic X Y Z A D).sameCounts.sameClauses.trans
        (hide_union_hide_sameClauses (Y.union Z) hX A).symm))

/-! ## Counts under rigidity -/

omit [DecidableEq Symbol] in
/-- `Rig_pub(A, D)` gives `Rig_pub(A, A ∪ D)`: the occurrences to fix are those with a symbol of
`D` and none of `A` in both. -/
theorem RigidPub.or_left {X : EnrichedObject ι Symbol} {D : Symbol → Prop}
    (h : RigidPub X A D) : RigidPub X A fun s => A s ∨ D s :=
  fun c e u b hu hb hB hA => h c e u b hu hb (hB.resolve_left hA) hA

/-- **Hiding twice with a context, on counts.** When no symbol of `A` occurs in `W` and `X`
satisfies `Rig_pub(A, D)`, `Hide_D(W ⊎ Hide_A(X)) ≈ Hide_{A∪D}(W ⊎ X)`: the map `q` of hiding
adequacy on `A ∪ D` is then injective (the paper's Theorem `thm:HA`, item 3). -/
theorem hide_union_hide_sameCounts (X : EnrichedObject ι Symbol) {W : EnrichedObject κ Symbol}
    (hW : W.Avoids A) (D : Symbol → Prop) (hrig : RigidPub X A D) :
    ((W.union (X.hide A)).hide D).SameCounts ((W.union X).hide fun s => A s ∨ D s) := by
  have hiso := hide_or_isomorphic ((labelsNotRequired_hide X A).union hW) D
  have hAB : ∀ s, A s → A s ∨ D s := fun _ h => Or.inl h
  have hq : ((W.union (X.hide A)).hide fun s => A s ∨ D s).SameCounts
      ((W.union X).hide fun s => A s ∨ D s) :=
    ⟨expansionClass X A W _ hAB, expansionClass_injective_of_rigidPub hAB hW hrig.or_left,
      expansionClass_surjective hAB hW, fun c => (residual_expansionClass hAB c).symm,
      fun _ => obligation_hide.trans ((obligation_union_hide X A).trans obligation_hide.symm)⟩
  exact hiso.symm.sameCounts.trans hq

/-- **Hiding twice, on counts** (the paper's Theorem `thm:algebra`, item (iii), and Proposition
`prop:coherence`, "in particular"): when every self-isomorphism of the representative of every
class of `X` for `A` fixes its unlinked occurrences with a symbol of `D`,
`Hide_D(Hide_A(X)) ≈ Hide_{A∪D}(X)`. -/
theorem hide_hide_sameCounts (X : EnrichedObject ι Symbol) (A D : Symbol → Prop)
    (hrig : RigidPub X A D) : ((X.hide A).hide D).SameCounts (X.hide fun s => A s ∨ D s) :=
  (hide_empty_union_isomorphic (X.hide A) D).symm.sameCounts.trans
    ((hide_union_hide_sameCounts X (avoids_empty A) D hrig).trans
      (hide_empty_union_isomorphic X _).sameCounts)

/-- **Associativity of composition, on counts** (the paper's Theorem `thm:algebra`, item (v)).
When no symbol of `A` occurs in `Z` and none of `D` in `X`, `X ⊎ Y` satisfies `Rig_pub(A, D)`
and `Y ⊎ Z` satisfies `Rig_pub(D, A)`, `(X ;_A Y) ;_D Z ≈ X ;_A (Y ;_D Z)`. -/
theorem compose_assoc_sameCounts (X : EnrichedObject ι Symbol) (Y : EnrichedObject κ Symbol)
    (Z : EnrichedObject ζ Symbol) (hZ : Z.Avoids A) (hX : X.Avoids D)
    (hXY : RigidPub (X.union Y) A D) (hYZ : RigidPub (Y.union Z) D A) :
    ((X.compose A Y).compose D Z).SameCounts (X.compose A (Y.compose D Z)) :=
  (compose_compose_isomorphic X Y Z A D).sameCounts.trans
    ((hide_union_hide_sameCounts (X.union Y) hZ D hXY).trans
      ((hide_union_union_isomorphic X Y Z A D).sameCounts.trans
        (hide_union_hide_sameCounts (Y.union Z) hX A hYZ).symm))

/-! ## Idempotence -/

/-- The interaction with one instance of `i` and no link. -/
def single (i : ι) : Interaction ι :=
  ⟨[i], []⟩

omit [DecidableEq Symbol] in
/-- Over an object whose labels are not required on `A`, an admissible interaction on `A` has
no link. -/
theorem links_eq_nil (hY : Y.LabelsNotRequired A) {δ : Interaction ι}
    (h : δ.Admissible Y.values A) : δ.links = [] := by
  cases hl : δ.links with
  | nil => rfl
  | cons l ls =>
      exfalso
      obtain ⟨a, a', ha, ha', hA, haa⟩ := h.complementary l (by rw [hl]; exact List.mem_cons_self ..)
      obtain ⟨b, σ, hb, rfl⟩ := literal_labels_of_values ha
      obtain ⟨b', σ', hb', rfl⟩ := literal_labels_of_values ha'
      exact hY b (isLabel_of_literal_labels hb)
        ⟨hA, b', Or.inl (isLabel_of_literal_labels hb'), Literal.Complementary.of_subst haa⟩

omit [DecidableEq Symbol] in
/-- Without links, an instance reaches only itself. -/
theorem eq_of_reaches {δ : Interaction ι} (hl : δ.links = []) {n m : Nat}
    (h : δ.Reaches n m) : m = n := by
  induction h with
  | refl => rfl
  | tail _ hadj _ =>
      obtain ⟨l, hl', -⟩ := hadj
      rw [hl] at hl'
      exact absurd hl' List.not_mem_nil

omit [DecidableEq Symbol] in
/-- Over an object whose labels are not required on `A`, an accepted interaction on `A` is a
single instance. -/
theorem eq_single (hY : Y.LabelsNotRequired A) {δ : Interaction ι} (h : Y.Accepted A δ) :
    ∃ i, δ = single i := by
  have hl := links_eq_nil hY h.admissible
  obtain ⟨insts, links⟩ := δ
  simp only at hl
  subst hl
  cases insts with
  | nil => exact absurd rfl h.admissible.nonempty
  | cons i rest =>
      cases rest with
      | nil => exact ⟨i, rfl⟩
      | cons j rest =>
          exfalso
          have h1 := eq_of_reaches rfl (h.admissible.connected 1 (by simp))
          exact absurd h1 Nat.one_ne_zero

omit [DecidableEq Symbol] in
/-- If no label is required on `A`, every single instance is accepted on `A`. -/
theorem accepted_single (hY : Y.LabelsNotRequired A) (i : ι) : Y.Accepted A (single i) where
  admissible :=
    { nonempty := List.cons_ne_nil _ _
      complementary := fun _ hl => absurd hl (List.not_mem_nil)
      disjoint := List.nodup_nil
      connected := fun n hn => by
        have : n = 0 := by simpa [single] using hn
        rw [this]
        exact Interaction.Reaches.refl 0 }
  solvable := ⟨Term.var, fun _ he => absurd he (List.not_mem_nil)⟩
  complete := fun _ b hb hl => absurd hl (hY b (isLabel_of_literal_labels hb))

omit [DecidableEq Symbol] in
/-- Single instances are isomorphic only when they are instances of one index. -/
theorem eq_of_isomorphic_single {i j : ι}
    (h : Interaction.Isomorphic (single i) (single j)) : i = j := by
  obtain ⟨e⟩ := h
  have hlt := e.toFun_lt 0 (by simp [single])
  have h0 : e.toFun 0 = 0 := by simpa [single] using hlt
  have hlab := e.label 0 (by simp [single])
  rw [h0] at hlab
  simpa [single] using hlab.symm

private theorem filterMap_range_getElem? {α β : Type _} (l : List α) (g : α → β) :
    (List.range l.length).filterMap (fun k => l[k]?.map g) = l.map g := by
  have h : (List.range l.length).map (fun k => l[k]?) = l.map some := by
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_map]
    by_cases hk : k < l.length
    · simp [hk]
    · simp [hk]
  have h2 : (List.range l.length).filterMap (fun k => l[k]?.map g) =
      ((List.range l.length).map fun k => l[k]?).filterMap (Option.map g) := by
    rw [List.filterMap_map]
    rfl
  rw [h2, h, List.filterMap_map]
  exact congrFun List.filterMap_eq_map l

/-- The residual of a single instance is a variant of its clause. -/
theorem residual_single_variant (Y : EnrichedObject ι Symbol) (i : ι) :
    LabelledClause.Variant (Y.clauses i) (Y.residual (single i)) := by
  obtain ⟨μ, hμ⟩ := Interaction.solvable_iff_unifier.mp
    (⟨Term.var, fun _ he => absurd he (List.not_mem_nil)⟩ :
      (single i).Solvable Y.values)
  obtain ⟨θ, hθ⟩ := (Interaction.unifier_principal hμ).2 Term.var
    (fun _ he => absurd he (List.not_mem_nil))
  have hres : Y.residual (single i) = (Y.clauses i).instantiate fun y => μ (slot 0 y) := by
    unfold residual
    rw [hμ, Option.getD_some]
    unfold residualWith LabelledClause.instantiate
    have hun : (single i).unlinked Y.values =
        (List.range (Y.clauses i).length).map fun k => (⟨0, k⟩ : Occurrence) := by
      simp [Interaction.unlinked, Interaction.occurrences, Interaction.endpoints, single, values,
        LabelledClause.values]
    rw [hun, List.filterMap_map]
    have hfun : ((fun o : Occurrence => (Y.labelledAt (single i) o).map
        (LabelledItem.instantiate fun y => μ (slot o.inst y))) ∘ fun k => (⟨0, k⟩ : Occurrence)) =
        fun k => (Y.clauses i)[k]?.map (LabelledItem.instantiate fun y => μ (slot 0 y)) := rfl
    rw [hfun, filterMap_range_getElem?]
  rw [hres]
  refine ⟨⟨fun y => μ (slot 0 y), List.Perm.refl _⟩,
    ⟨fun z => (θ z).subst fun w => Term.var ((w - 1) / 2), ?_⟩⟩
  rw [LabelledClause.instantiate_instantiate]
  have hback : (fun y => (μ (slot 0 y)).subst fun z => (θ z).subst
      fun w => Term.var ((w - 1) / 2)) = Term.var := by
    funext y
    rw [← Term.subst_comp, ← hθ (slot 0 y)]
    simp [Term.subst, slot]
  rw [hback, LabelledClause.instantiate_var]

/-- The class of a single instance, over an object whose labels are not required. -/
noncomputable def singleClass (hY : Y.LabelsNotRequired A) (i : ι) : EnrichedExecution Y A :=
  EnrichedExecution.mk Y A (single i) (accepted_single hY i)

/-- **Hiding an object whose labels are not required.** Over an object `Y` whose labels are not
required on `A`, the classes on `A` are the single instances, one for each index, each with its
clause as residual up to variants (`EnrichedObject.singleClass`). So `Y` and `Hide_A(Y)` have
the same counts: the labelled clauses correspond, and hiding keeps the obligations. -/
theorem sameCounts_hide (hY : Y.LabelsNotRequired A) : Y.SameCounts (Y.hide A) := by
  refine ⟨singleClass hY, fun i j hij => ?_, fun c => ?_, fun i => ?_, fun _ => obligation_hide.symm⟩
  · exact eq_of_isomorphic_single ((EnrichedExecution.mk_eq_mk Y A).mp hij)
  · obtain ⟨δ, hδ, rfl⟩ := EnrichedExecution.exists_mk Y A c
    obtain ⟨i, rfl⟩ := eq_single hY hδ
    exact ⟨i, rfl⟩
  · exact (residual_single_variant Y i).trans (EnrichedExecution.residual_mk Y A _ _)

/-- **Hiding twice is hiding once** (the paper's Theorem `thm:algebra`, item (vi), first
relation): `Hide_A(Hide_A(X))` is isomorphic to `Hide_A(X)`, with the same extra obligations.
It is not an equality, since hiding reads each residual off a representative. -/
theorem hide_hide_self (X : EnrichedObject ι Symbol) (A : Symbol → Prop) :
    ((X.hide A).hide A).Isomorphic (X.hide A) := by
  obtain ⟨f, hinj, hsurj, hv, -⟩ := (sameCounts_hide (labelsNotRequired_hide X A)).symm
  exact ⟨f, hinj, hsurj, hv, fun _ => obligation_hide⟩

/-- The labels of `Exh_P(Ψ)` are the literals of `Ψ` at unlinked occurrences of the
representatives. -/
theorem exists_unlinked_of_isLabel_ofModule {Ψ : ι → Clause Symbol} {P : Symbol → Prop}
    {b : Literal Symbol} (h : (ofModule Ψ P).IsLabel b) :
    ∃ c u, u ∈ (Execution.rep Ψ P .maximal c).unlinked Ψ ∧
      (Execution.rep Ψ P .maximal c).item Ψ u = some (.literal b) := by
  obtain ⟨c, hc⟩ := h
  have hc' : Item.literal b ∈ ((embed Ψ).residualWith (Execution.rep Ψ P .maximal c)
      (((Execution.rep Ψ P .maximal c).unifier (embed Ψ).values).getD Term.var)).labels := hc
  rw [labels_residualWith, List.mem_filterMap, embed_values, embed_labels] at hc'
  obtain ⟨u, hu, hub⟩ := hc'
  exact ⟨c, u, hu, hub⟩

/-- **No label of the enriched execution of a module is required** on its private symbols: a
label with a private symbol labels an unlinked occurrence of a representative accepted under
structural maximality, so it has no partner in `Ψ`, while the obligations are literals of `Ψ`,
and the extra obligations have no private symbol. -/
theorem labelsNotRequired_ofModule (Ψ : ι → Clause Symbol) (P : Symbol → Prop) :
    (ofModule Ψ P).LabelsNotRequired P := by
  rintro b hb ⟨hP, b', hb', hbb⟩
  obtain ⟨c, u, hu, hub⟩ := exists_unlinked_of_isLabel_ofModule hb
  obtain ⟨i, hi⟩ : ∃ i, Item.literal b' ∈ Ψ i := by
    rcases hb' with hl | ⟨-, hs⟩
    · obtain ⟨c', u', -, hu'⟩ := exists_unlinked_of_isLabel_ofModule hl
      obtain ⟨i, -, hi⟩ := Interaction.item_eq_some.mp hu'
      exact ⟨i, List.mem_of_getElem? hi⟩
    · exact hs
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hi
  exact (Interaction.mem_unlinked.mp hu).2
    ((Execution.rep_accepted Ψ P .maximal c).complete u b (Interaction.literal_eq_some.mpr hub)
      ⟨hP, i, k, b', hk, hbb⟩)

/-! ## Against contexts -/

/-- A context avoiding the larger selection avoids the smaller one, so `≡E` for `P` gives `≡E`
for every selection containing `P`. -/
theorem ContextEquivE.mono {X : EnrichedObject ι Symbol} {X' : EnrichedObject κ Symbol}
    {P Q : Symbol → Prop} (h : ContextEquivE P X X') (hPQ : ∀ s, P s → Q s) :
    ContextEquivE Q X X' :=
  fun ζ W hW => h ζ W (hW.mono hPQ)

/-- **Reindexing along a bijection keeps the counts against every context**: `X.reindex f` and
`X` are `≡N` for every selection. -/
theorem contextEquivN_reindex {X : EnrichedObject κ Symbol} {f : ι → κ} {g : κ → ι}
    (hfg : ∀ k, f (g k) = k) (hgf : ∀ i, g (f i) = i) (P : Symbol → Prop) :
    ContextEquivN P (X.reindex f) X := by
  intro ζ W _
  have heq : W.union (X.reindex f) =
      (W.union X).reindex (Sum.elim Sum.inl fun i => Sum.inr (f i)) := by
    apply ext
    · funext s
      rcases s with w | i <;> rfl
    · rfl
  rw [heq]
  refine countsAgree_reindex (g := Sum.elim Sum.inl fun k => Sum.inr (g k)) (fun s => ?_)
    (fun s => ?_) _
  · rcases s with w | k
    · rfl
    · exact congrArg Sum.inr (hfg k)
  · rcases s with w | i
    · rfl
    · exact congrArg Sum.inr (hgf i)

/-- **Union is commutative against every context** (the paper's Theorem `thm:algebra`, item
(i)): `X ⊎ Y ≡N Y ⊎ X` for every selection. -/
theorem contextEquivN_union_comm (X : EnrichedObject ι Symbol) (Y : EnrichedObject κ Symbol)
    (P : Symbol → Prop) : ContextEquivN P (X.union Y) (Y.union X) := by
  rw [union_comm X Y]
  exact contextEquivN_reindex swap_swap swap_swap P

/-- **Union is associative against every context** (the paper's Theorem `thm:algebra`, item
(i)): `(X ⊎ Y) ⊎ Z ≡N X ⊎ (Y ⊎ Z)` for every selection. -/
theorem contextEquivN_union_assoc (X : EnrichedObject ι Symbol) (Y : EnrichedObject κ Symbol)
    (Z : EnrichedObject ζ Symbol) (P : Symbol → Prop) :
    ContextEquivN P ((X.union Y).union Z) (X.union (Y.union Z)) := by
  rw [union_assoc X Y Z]
  exact contextEquivN_reindex sumAssoc_sumAssocInv sumAssocInv_sumAssoc P

/-- **The empty object is a unit against every context** (the paper's Theorem `thm:algebra`,
item (i)): `∅ ⊎ X ≡N X` for every selection. -/
theorem contextEquivN_empty_union (X : EnrichedObject ι Symbol) (P : Symbol → Prop) :
    ContextEquivN P (empty.union X : EnrichedObject (PEmpty ⊕ ι) Symbol) X := by
  rw [empty_union X]
  refine contextEquivN_reindex (g := Sum.inr) (fun _ => rfl) (fun s => ?_) P
  rcases s with e | i
  · exact e.elim
  · rfl

/-- Hiding symbols that every admissible context avoids keeps the resolvents against every
context: `Hide_A(X) ≡E X` for every selection `P` containing `A` (the paper's Theorem `thm:HA`,
item 1). -/
theorem contextEquivE_hide (X : EnrichedObject ι Symbol) {A P : Symbol → Prop}
    (hAP : ∀ s, A s → P s) : ContextEquivE P (X.hide A) X :=
  fun _ _ hW => hiding_resolventsAgree (X := X) (B := fun _ => True) (fun _ _ => trivial)
    (hW.mono hAP)

/-- **Associativity of composition against contexts** (the paper's Theorem `thm:algebra`, item
(v), the reading `≡E`). When no symbol of `A` occurs in `Z` and none of `D` in `X`,
`(X ;_A Y) ;_D Z ≡E X ;_A (Y ;_D Z)` for `A ∪ D`: both are `≡E` to the union of the three,
by hiding adequacy, the congruence of `≡E` for union and the algebra of union. -/
theorem compose_assoc_contextEquivE (X : EnrichedObject ι Symbol) (Y : EnrichedObject κ Symbol)
    (Z : EnrichedObject ζ Symbol) (hZ : Z.Avoids A) (hX : X.Avoids D) :
    ContextEquivE (fun s => A s ∨ D s) ((X.compose A Y).compose D Z)
      (X.compose A (Y.compose D Z)) := by
  have hL : ContextEquivE (fun s => A s ∨ D s) ((X.compose A Y).compose D Z)
      (X.union (Y.union Z)) :=
    (contextEquivE_hide ((X.compose A Y).union Z) fun _ hs => Or.inr hs).trans
      ((((contextEquivE_hide (X.union Y) fun _ hs => hs).union hZ).mono
        fun _ hs => Or.inl hs).trans
      (contextEquivN_union_assoc X Y Z _).contextEquivE)
  have hR : ContextEquivE (fun s => A s ∨ D s) (X.compose A (Y.compose D Z))
      (X.union (Y.union Z)) :=
    (contextEquivE_hide (X.union (Y.compose D Z)) fun _ hs => Or.inl hs).trans
      ((contextEquivN_union_comm X (Y.compose D Z) _).contextEquivE.trans
        ((((contextEquivE_hide (Y.union Z) fun _ hs => hs).union hX).mono
          fun _ hs => Or.inr hs).trans
        (contextEquivN_union_comm (Y.union Z) X _).contextEquivE))
  exact hL.trans hR.symm

/-- **Hiding the private symbols again** (the paper's Theorem `thm:algebra`, item (vi), second
relation): `Hide_P(Exh_P(Ψ))` and `Exh_P(Ψ)` have the same counts, with the same obligations.
The extra obligations differ: hiding adds the labels to them. -/
theorem hide_ofModule_sameCounts (Ψ : ι → Clause Symbol) (P : Symbol → Prop) :
    ((ofModule Ψ P).hide P).SameCounts (ofModule Ψ P) :=
  (sameCounts_hide (labelsNotRequired_ofModule Ψ P)).symm

/-! ## Deprecated names

The names of three declarations above before the requirement vocabulary. The structure paper's
results ledger and appendix of Lean declarations still cite them. -/

omit [DecidableEq Symbol] in
/-- The old name of `EnrichedObject.LabelsNotRequired`. -/
@[deprecated LabelsNotRequired (since := "2026-12-22")]
abbrev LabelsUnlinkable (Y : EnrichedObject ι Symbol) (A : Symbol → Prop) : Prop :=
  Y.LabelsNotRequired A

/-- The old name of `EnrichedObject.labelsNotRequired_hide`. -/
@[deprecated labelsNotRequired_hide (since := "2026-12-22")]
theorem labelsUnlinkable_hide (X : EnrichedObject ι Symbol) (A : Symbol → Prop) :
    (X.hide A).LabelsNotRequired A :=
  labelsNotRequired_hide X A

omit [DecidableEq Symbol] in
/-- The old name of `EnrichedObject.LabelsNotRequired.union`. -/
@[deprecated LabelsNotRequired.union (since := "2026-12-22")]
theorem LabelsUnlinkable.union {W : EnrichedObject κ Symbol} {Y : EnrichedObject ι Symbol}
    {A : Symbol → Prop} (hW : W.Avoids A) (hY : Y.LabelsNotRequired A) :
    (W.union Y).LabelsNotRequired A :=
  LabelsNotRequired.union hW hY

end EnrichedObject

end TranscendentalSyntax
