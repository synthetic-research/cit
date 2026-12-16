import TranscendentalSyntax.Execution.Reindexing

/-!
# Orthogonality: the tests ⊥fin and ⊥1

Two programmes `P₁` and `P₂` are tested together: the test executes their union
`Sum.elim P₁ P₂` on the selected symbols `A`, with a completion `c`, and observes the execution.
Each test has two readings.

* **Counts.** The execution is a collection of classes, and the test counts them. `P₁` and `P₂` are
  orthogonal for ⊥fin when the union has finitely many classes (`Orthogonal.FiniteClasses`), and
  for ⊥1 when it has exactly one (`Orthogonal.OneClass`).
* **Sets.** The execution is read as the set of the resolvents of its accepted interactions, up to
  variants (permutation and renaming). ⊥fin holds when finitely many clauses are, up to variants,
  all the resolvents (`Orthogonal.FiniteResolvents`), and ⊥1 when there is an accepted interaction
  and all resolvents are variants of each other (`Orthogonal.OneResolvent`).

The readings on sets are defined for any programme (`Execution.FiniteResolvents`,
`Execution.OneResolvent`), and:

* the reading on counts implies the reading on sets (`Execution.FiniteClasses.finiteResolvents`,
  `Execution.OneClass.oneResolvent`), and one class or one resolvent implies finitely many
  (`Execution.OneClass.finiteClasses`, `Execution.OneResolvent.finiteResolvents`);
* both readings transfer along a correspondence of executions (`Execution.Correspondence`, in
  `Execution/Reindexing.lean`), so they do not depend on how the programme is presented;
* hence the tests are symmetric (`Orthogonal.finiteClasses_comm`, `Orthogonal.oneClass_comm`, …),
  and unchanged when each clause is replaced by a variant (`Orthogonal.finiteClasses_of_variant`,
  …).

The readings differ: two classes with the same resolvent count twice but give one resolvent.

Sources. ES2022, Definition 5.1: `Φ₁ ⊥fin_A Φ₂` when `|Ex_A(Φ₁ ⊎ Φ₂)| < ∞`, and `Φ₁ ⊥1_A Φ₂`
when `|Ex_A(Φ₁ ⊎ Φ₂)| = 1`, where `Ex_A` is the execution on the colours `A` (Definition 2.27) and
`⊎` the union of constellations. ES2022 executes with saturated diagrams, which are the
structurally maximal interactions (`Completion.maximal`); the tests here take the completion as a
parameter. ES2022 states symmetry ("orthogonality relations are symmetric", after Definition 5.1)
without proof; here it is `Orthogonal.finiteClasses_comm` and its companions. The paper's two
readings of an execution, on counts and on sets, are its Definition 2.13 (`def:readings`), over the
two presentations of its Definition 2.11 (`def:execution`, items F7 and F8): one clause for each
class, and the set of resolvents up to variants. ⊥R, the third test of ES2022's Definition 5.1, is
in `Sources/Tests/Roots.lean`.
-/

namespace TranscendentalSyntax

universe u u' v

variable {ι : Type u} {ι' : Type u'} {Symbol : Type v}

namespace Execution

section Sets

variable [DecidableEq Symbol] (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion)

/-- Finitely many resolvents, up to variants: a list of clauses contains a variant of the resolvent
of each accepted interaction. -/
def FiniteResolvents : Prop :=
  ∃ L : List (Clause Symbol), ∀ δ : Interaction ι, δ.Accepted P A c →
    ∃ r ∈ L, Clause.Variant (δ.resolvent P) r

/-- Exactly one resolvent, up to variants: there is an accepted interaction, and the resolvent of
each accepted interaction is a variant of its resolvent. -/
def OneResolvent : Prop :=
  ∃ δ : Interaction ι, δ.Accepted P A c ∧ ∀ δ' : Interaction ι, δ'.Accepted P A c →
    Clause.Variant (δ'.resolvent P) (δ.resolvent P)

variable {P A c}

/-- Finitely many classes give finitely many resolvents. -/
theorem FiniteClasses.finiteResolvents (h : FiniteClasses P A c) : FiniteResolvents P A c := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L.map (·.resolvent P), fun δ hδ => ?_⟩
  obtain ⟨δ', hδ', ⟨e⟩⟩ := hL δ hδ
  exact ⟨δ'.resolvent P, List.mem_map_of_mem hδ', e.resolvent_variant P⟩

/-- One class gives one resolvent. -/
theorem OneClass.oneResolvent (h : OneClass P A c) : OneResolvent P A c := by
  obtain ⟨δ, hδ, hall⟩ := h
  refine ⟨δ, hδ, fun δ' hδ' => ?_⟩
  obtain ⟨e⟩ := hall δ' hδ'
  exact (e.resolvent_variant P).symm

theorem OneResolvent.finiteResolvents (h : OneResolvent P A c) : FiniteResolvents P A c := by
  obtain ⟨δ, -, hall⟩ := h
  exact ⟨[δ.resolvent P], fun δ' hδ' => ⟨_, List.mem_singleton_self _, hall δ' hδ'⟩⟩

/-- On sets, one resolvent is: some class, and the resolvents of any two classes are variants. -/
theorem oneResolvent_iff :
    OneResolvent P A c ↔ Nonempty (Execution P A c) ∧
      ∀ κ κ' : Execution P A c, Clause.Variant (resolvent P A c κ) (resolvent P A c κ') := by
  constructor
  · rintro ⟨δ, hδ, hall⟩
    refine ⟨⟨mk P A c δ hδ⟩, fun κ κ' => ?_⟩
    have hres : ∀ κ : Execution P A c, Clause.Variant (resolvent P A c κ) (δ.resolvent P) :=
      fun κ => hall _ (rep_accepted P A c κ)
    exact (hres κ).trans (hres κ').symm
  · rintro ⟨⟨κ⟩, hall⟩
    refine ⟨rep P A c κ, rep_accepted P A c κ, fun δ' hδ' => ?_⟩
    exact (resolvent_mk_variant hδ').symm.trans (hall (mk P A c δ' hδ') κ)

end Sets

theorem OneClass.finiteClasses {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion}
    (h : OneClass P A c) : FiniteClasses P A c := by
  obtain ⟨δ, -, hall⟩ := h
  exact ⟨[δ], fun δ' hδ' => ⟨δ, List.mem_singleton_self _, (hall δ' hδ').symm⟩⟩

/-- On counts, one class is: some class, and any two classes are equal. -/
theorem oneClass_iff {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion} :
    OneClass P A c ↔ Nonempty (Execution P A c) ∧ ∀ κ κ' : Execution P A c, κ = κ' := by
  constructor
  · rintro ⟨δ, hδ, hall⟩
    refine ⟨⟨mk P A c δ hδ⟩, fun κ κ' => ?_⟩
    induction κ using Quotient.inductionOn with
    | h δ₁ =>
      induction κ' using Quotient.inductionOn with
      | h δ₂ =>
        exact Quotient.sound ((hall δ₁.1 δ₁.2).symm.trans (hall δ₂.1 δ₂.2))
  · rintro ⟨⟨κ⟩, hall⟩
    refine ⟨rep P A c κ, rep_accepted P A c κ, fun δ' hδ' => ?_⟩
    have h₁ := isomorphic_rep P A c δ' hδ'
    rw [hall (mk P A c δ' hδ') κ] at h₁
    exact h₁.symm

/-- On counts, finitely many classes is: a list of classes contains every class. -/
theorem finiteClasses_iff_list {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion} :
    FiniteClasses P A c ↔ ∃ L : List (Execution P A c), ∀ κ, κ ∈ L := by
  constructor
  · intro h
    obtain ⟨L, hacc, hL⟩ := (finiteClasses_iff_accepted P A c).1 h
    refine ⟨L.attach.map fun δ => mk P A c δ.1 (hacc δ.1 δ.2), fun κ => ?_⟩
    induction κ using Quotient.inductionOn with
    | h δ =>
      obtain ⟨δ', hδ', hiso⟩ := hL δ.1 δ.2
      exact List.mem_map.2 ⟨⟨δ', hδ'⟩, List.mem_attach _ _, Quotient.sound hiso.symm⟩
  · rintro ⟨L, hL⟩
    exact ⟨L.map (rep P A c), fun δ hδ =>
      ⟨_, List.mem_map_of_mem (hL (mk P A c δ hδ)), isomorphic_rep P A c δ hδ⟩⟩

namespace Correspondence

variable [DecidableEq Symbol] {P : ι → Clause Symbol} {Q : ι' → Clause Symbol}
  {A : Symbol → Prop} {c : Completion}

theorem finiteResolvents (C : Correspondence P Q A c) (h : FiniteResolvents P A c) :
    FiniteResolvents Q A c := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, fun δ hδ => ?_⟩
  obtain ⟨r, hr, hv⟩ := hL _ (C.accepted_invFun δ hδ)
  exact ⟨r, hr, (C.resolvent_invFun δ hδ).symm.trans hv⟩

theorem finiteResolvents_iff (C : Correspondence P Q A c) :
    FiniteResolvents P A c ↔ FiniteResolvents Q A c :=
  ⟨C.finiteResolvents, C.symm.finiteResolvents⟩

theorem oneResolvent (C : Correspondence P Q A c) (h : OneResolvent P A c) :
    OneResolvent Q A c := by
  obtain ⟨δ, hδ, hall⟩ := h
  refine ⟨C.toFun δ, C.accepted_toFun δ hδ, fun δ' hδ' => ?_⟩
  have h₁ := hall _ (C.accepted_invFun δ' hδ')
  exact (C.resolvent_invFun δ' hδ').symm.trans (h₁.trans (C.resolvent_toFun δ hδ).symm)

theorem oneResolvent_iff (C : Correspondence P Q A c) :
    OneResolvent P A c ↔ OneResolvent Q A c :=
  ⟨C.oneResolvent, C.symm.oneResolvent⟩

end Correspondence

end Execution

namespace Orthogonal

variable {ι₁ : Type u} {ι₂ : Type u'}

section Definitions

variable (P₁ : ι₁ → Clause Symbol) (P₂ : ι₂ → Clause Symbol) (A : Symbol → Prop) (c : Completion)

/-- ⊥fin on counts: the union has finitely many classes. -/
def FiniteClasses : Prop :=
  Execution.FiniteClasses (Sum.elim P₁ P₂) A c

/-- ⊥1 on counts: the union has exactly one class. -/
def OneClass : Prop :=
  Execution.OneClass (Sum.elim P₁ P₂) A c

/-- ⊥fin on sets: the union has finitely many resolvents, up to variants. -/
def FiniteResolvents [DecidableEq Symbol] : Prop :=
  Execution.FiniteResolvents (Sum.elim P₁ P₂) A c

/-- ⊥1 on sets: the union has exactly one resolvent, up to variants. -/
def OneResolvent [DecidableEq Symbol] : Prop :=
  Execution.OneResolvent (Sum.elim P₁ P₂) A c

end Definitions

variable {P₁ : ι₁ → Clause Symbol} {P₂ : ι₂ → Clause Symbol} {A : Symbol → Prop} {c : Completion}

theorem FiniteClasses.finiteResolvents [DecidableEq Symbol] (h : FiniteClasses P₁ P₂ A c) :
    FiniteResolvents P₁ P₂ A c :=
  Execution.FiniteClasses.finiteResolvents h

theorem OneClass.oneResolvent [DecidableEq Symbol] (h : OneClass P₁ P₂ A c) :
    OneResolvent P₁ P₂ A c :=
  Execution.OneClass.oneResolvent h

theorem OneClass.finiteClasses (h : OneClass P₁ P₂ A c) : FiniteClasses P₁ P₂ A c :=
  Execution.OneClass.finiteClasses h

theorem OneResolvent.finiteResolvents [DecidableEq Symbol] (h : OneResolvent P₁ P₂ A c) :
    FiniteResolvents P₁ P₂ A c :=
  Execution.OneResolvent.finiteResolvents h

section Symmetry

/-- Exchanging the two sides of a union is a correspondence of executions. -/
def swap [DecidableEq Symbol] (P₁ : ι₁ → Clause Symbol) (P₂ : ι₂ → Clause Symbol)
    (A : Symbol → Prop) (c : Completion) :
    Execution.Correspondence (Sum.elim P₁ P₂) (Sum.elim P₂ P₁) A c :=
  Execution.Correspondence.reindex Sum.swap Sum.swap Sum.swap_swap Sum.swap_swap
    (fun i => by cases i <;> rfl) A c

theorem finiteClasses_comm : FiniteClasses P₁ P₂ A c ↔ FiniteClasses P₂ P₁ A c := by
  classical
  exact (swap P₁ P₂ A c).finiteClasses_iff

theorem oneClass_comm : OneClass P₁ P₂ A c ↔ OneClass P₂ P₁ A c := by
  classical
  exact (swap P₁ P₂ A c).oneClass_iff

theorem finiteResolvents_comm [DecidableEq Symbol] :
    FiniteResolvents P₁ P₂ A c ↔ FiniteResolvents P₂ P₁ A c :=
  (swap P₁ P₂ A c).finiteResolvents_iff

theorem oneResolvent_comm [DecidableEq Symbol] :
    OneResolvent P₁ P₂ A c ↔ OneResolvent P₂ P₁ A c :=
  (swap P₁ P₂ A c).oneResolvent_iff

end Symmetry

section Variants

variable {Q₁ : ι₁ → Clause Symbol} {Q₂ : ι₂ → Clause Symbol}

/-- Replacing each clause of both sides by a variant is a correspondence of executions. -/
noncomputable def ofVariant [DecidableEq Symbol] (h₁ : ∀ i, Clause.Variant (P₁ i) (Q₁ i))
    (h₂ : ∀ i, Clause.Variant (P₂ i) (Q₂ i)) (A : Symbol → Prop) (c : Completion) :
    Execution.Correspondence (Sum.elim P₁ P₂) (Sum.elim Q₁ Q₂) A c :=
  Execution.Correspondence.ofVariant (fun i => by cases i with
    | inl i => exact h₁ i
    | inr i => exact h₂ i) A c

theorem finiteClasses_of_variant (h₁ : ∀ i, Clause.Variant (P₁ i) (Q₁ i))
    (h₂ : ∀ i, Clause.Variant (P₂ i) (Q₂ i)) :
    FiniteClasses P₁ P₂ A c ↔ FiniteClasses Q₁ Q₂ A c := by
  classical
  exact (ofVariant h₁ h₂ A c).finiteClasses_iff

theorem oneClass_of_variant (h₁ : ∀ i, Clause.Variant (P₁ i) (Q₁ i))
    (h₂ : ∀ i, Clause.Variant (P₂ i) (Q₂ i)) : OneClass P₁ P₂ A c ↔ OneClass Q₁ Q₂ A c := by
  classical
  exact (ofVariant h₁ h₂ A c).oneClass_iff

theorem finiteResolvents_of_variant [DecidableEq Symbol] (h₁ : ∀ i, Clause.Variant (P₁ i) (Q₁ i))
    (h₂ : ∀ i, Clause.Variant (P₂ i) (Q₂ i)) :
    FiniteResolvents P₁ P₂ A c ↔ FiniteResolvents Q₁ Q₂ A c :=
  (ofVariant h₁ h₂ A c).finiteResolvents_iff

theorem oneResolvent_of_variant [DecidableEq Symbol] (h₁ : ∀ i, Clause.Variant (P₁ i) (Q₁ i))
    (h₂ : ∀ i, Clause.Variant (P₂ i) (Q₂ i)) :
    OneResolvent P₁ P₂ A c ↔ OneResolvent Q₁ Q₂ A c :=
  (ofVariant h₁ h₂ A c).oneResolvent_iff

end Variants

end Orthogonal

end TranscendentalSyntax
