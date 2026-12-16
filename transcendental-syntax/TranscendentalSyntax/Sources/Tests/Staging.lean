import TranscendentalSyntax.Staging.Counting
import TranscendentalSyntax.Staging.FiniteCase
import TranscendentalSyntax.Execution.Readings
import TranscendentalSyntax.Sources.Tests.Orthogonality

/-!
# The tests under staging

A programme `Ψ'` can be tested against a programme `Ψ` (`Sources/Tests/Orthogonality.lean`), or against
the execution of `Ψ`: the programme `Execution.resolvent Ψ A c`, indexed by the classes of that
execution, each with its resolvent. The union of `Ψ'` and the execution of `Ψ` is the staged
programme `staged Ψ' Ψ (Execution.rep Ψ A c)`, up to unfolding definitions, and the union of `Ψ'`
and `Ψ` is the direct one. So the results on staging compare the two tests.

This module proves that the tests ⊥fin and ⊥1 give the same answer against `Ψ` and against its
execution, in both readings, for two completions:

* **Closure.** `Ψ` is executed first, closed on `A`; the test is closed on `C ⊇ A`; and no literal
  of `Ψ'` has a symbol of `A` (`Private Ψ' A`).
* **Structural maximality.** Both executions are structurally maximal on `A`, under the paper's
  conditions (Sep), (L1) and (L2).

On counts (`Orthogonal.FiniteClasses`, `Orthogonal.OneClass`), from `Staging/FiniteCase.lean`:

* ⊥fin: `Orthogonal.finiteClasses_staged_iff_closed`, `Orthogonal.finiteClasses_staged_iff_maximal`;
* ⊥1: `Orthogonal.oneClass_staged_iff_closed`, `Orthogonal.oneClass_staged_iff_maximal`;
* exactly one class, whose resolvent is a variant of a given clause `η`:
  `Orthogonal.oneClass_variant_staged_iff_closed`, `Orthogonal.oneClass_variant_staged_iff_maximal`.

On sets (`Orthogonal.FiniteResolvents`, `Orthogonal.OneResolvent`), the tests depend only on the
resolvents up to variants, so the same resolvents suffice (Corollary 4.8, item 1, in
`Staging/Counting.lean`), with no finiteness:

* ⊥fin: `Orthogonal.finiteResolvents_staged_iff_closed`,
  `Orthogonal.finiteResolvents_staged_iff_maximal`;
* ⊥1: `Orthogonal.oneResolvent_staged_iff_closed`, `Orthogonal.oneResolvent_staged_iff_maximal`;
* some class, and the resolvent of each is a variant of a given clause `η`:
  `Orthogonal.oneResolvent_variant_staged_iff_closed`,
  `Orthogonal.oneResolvent_variant_staged_iff_maximal`.

They rest on three facts about executions with the same resolvents: they have finitely many
resolvents together (`Execution.SameResolvents.finiteResolvents_iff`), exactly one together
(`Execution.SameResolvents.oneResolvent_iff`), and exactly one that is a variant of `η` together
(`Execution.SameResolvents.oneResolvent_variant_iff`).

ES2022's ⊥R is not invariant under staging (`Audit/RootsStaging.lean`).

Sources.
* The design note (`docs/reconstruction.md`), §4.2, item 3: "So ⊥fin and ⊥1 are invariant under
  staging." And §2.8: "The library's tests are ⊥fin and ⊥1. Under closure, staging preserves them,
  and preserves uniqueness with a given resolvent."
* ES2022's orthogonalities ⊥fin and ⊥1 (Definition 5.1), in the two readings of
  `Sources/Tests/Orthogonality.lean`. The paper, in its subsection on bracketings (`sec:bracketings`),
  notes that ES2022's invariance of orthogonality under execution (Lemma 5.2) "compares the same
  observable of `U` and `S` for `Ψ = Φ`". The results here are such comparisons, for ⊥fin and ⊥1,
  under the conditions above; ES2022's Lemma 5.2 itself, as printed, is not proved here.
-/

namespace TranscendentalSyntax

universe u u' v

variable {Symbol : Type v}

namespace Execution

variable [DecidableEq Symbol] {ι : Type u} {ι' : Type u'} {P : ι → Clause Symbol}
  {A : Symbol → Prop} {c : Completion} {P' : ι' → Clause Symbol} {A' : Symbol → Prop}
  {c' : Completion}

/-- **The same resolvents keep finitely many resolvents.** -/
theorem SameResolvents.finiteResolvents (h : SameResolvents P A c P' A' c')
    (hP : FiniteResolvents P A c) : FiniteResolvents P' A' c' := by
  obtain ⟨L, hL⟩ := hP
  refine ⟨L, fun δ' hδ' => ?_⟩
  obtain ⟨δ, hδ, hv⟩ := (sameResolvents_iff.1 h).2 δ' hδ'
  obtain ⟨r, hr, hvr⟩ := hL δ hδ
  exact ⟨r, hr, hv.trans hvr⟩

/-- Executions with the same resolvents have finitely many resolvents together. -/
theorem SameResolvents.finiteResolvents_iff (h : SameResolvents P A c P' A' c') :
    FiniteResolvents P A c ↔ FiniteResolvents P' A' c' :=
  ⟨h.finiteResolvents, h.symm.finiteResolvents⟩

/-- **The same resolvents keep exactly one resolvent.** -/
theorem SameResolvents.oneResolvent (h : SameResolvents P A c P' A' c')
    (hP : OneResolvent P A c) : OneResolvent P' A' c' := by
  obtain ⟨δ, hδ, hall⟩ := hP
  obtain ⟨δ', hδ', hv⟩ := (sameResolvents_iff.1 h).1 δ hδ
  refine ⟨δ', hδ', fun δ₁' hδ₁' => ?_⟩
  obtain ⟨δ₁, hδ₁, hv₁⟩ := (sameResolvents_iff.1 h).2 δ₁' hδ₁'
  exact hv₁.trans ((hall δ₁ hδ₁).trans hv)

/-- Executions with the same resolvents have exactly one resolvent together. -/
theorem SameResolvents.oneResolvent_iff (h : SameResolvents P A c P' A' c') :
    OneResolvent P A c ↔ OneResolvent P' A' c' :=
  ⟨h.oneResolvent, h.symm.oneResolvent⟩

/-- **The same resolvents keep exactly one resolvent, a variant of a given clause**: some class, and
the resolvent of each is a variant of `η`. -/
theorem SameResolvents.oneResolvent_variant (h : SameResolvents P A c P' A' c')
    {η : Clause Symbol}
    (hP : Nonempty (Execution P A c) ∧ ∀ κ, Clause.Variant (resolvent P A c κ) η) :
    Nonempty (Execution P' A' c') ∧ ∀ κ', Clause.Variant (resolvent P' A' c' κ') η := by
  obtain ⟨⟨κ⟩, hη⟩ := hP
  obtain ⟨κ', -⟩ := h.1 κ
  refine ⟨⟨κ'⟩, fun κ₁' => ?_⟩
  obtain ⟨κ₁, hv⟩ := h.2 κ₁'
  exact hv.trans (hη κ₁)

/-- Executions with the same resolvents have exactly one resolvent, a variant of `η`, together. -/
theorem SameResolvents.oneResolvent_variant_iff (h : SameResolvents P A c P' A' c')
    {η : Clause Symbol} :
    (Nonempty (Execution P A c) ∧ ∀ κ, Clause.Variant (resolvent P A c κ) η) ↔
      (Nonempty (Execution P' A' c') ∧ ∀ κ', Clause.Variant (resolvent P' A' c' κ') η) :=
  ⟨h.oneResolvent_variant, h.symm.oneResolvent_variant⟩

end Execution

namespace Orthogonal

variable [DecidableEq Symbol] {ι : Type u} {ι' : Type u'} {Ψ' : ι' → Clause Symbol}
  {Ψ : ι → Clause Symbol}

/-! ### Closure -/

section Closed

variable {A C : Symbol → Prop}

/-- **⊥fin on counts is invariant under staging, under closure.** When no literal of `Ψ'` has a
symbol of `A`, `Ψ'` passes ⊥fin, closed on `C ⊇ A`, against the execution of `Ψ` closed on `A`
exactly when it passes ⊥fin against `Ψ`. -/
theorem finiteClasses_staged_iff_closed (hAC : ∀ x, A x → C x) (hpriv : Staging.Private Ψ' A) :
    FiniteClasses Ψ' (Execution.resolvent Ψ A .closed) C .closed ↔
      FiniteClasses Ψ' Ψ C .closed :=
  Staging.finiteClasses_iff_closed hAC hpriv

/-- **⊥1 on counts is invariant under staging, under closure**, when no literal of `Ψ'` has a
symbol of `A`. -/
theorem oneClass_staged_iff_closed (hAC : ∀ x, A x → C x) (hpriv : Staging.Private Ψ' A) :
    OneClass Ψ' (Execution.resolvent Ψ A .closed) C .closed ↔ OneClass Ψ' Ψ C .closed :=
  Staging.oneClass_iff_closed hAC hpriv

/-- **Uniqueness of a class with a given resolvent is invariant under staging, under closure**,
when no literal of `Ψ'` has a symbol of `A`: exactly one class, whose resolvent is a variant of
`η`. -/
theorem oneClass_variant_staged_iff_closed (hAC : ∀ x, A x → C x)
    (hpriv : Staging.Private Ψ' A) (η : Clause Symbol) :
    (OneClass Ψ' (Execution.resolvent Ψ A .closed) C .closed ∧
        ∀ κ, Clause.Variant
          (Execution.resolvent (Sum.elim Ψ' (Execution.resolvent Ψ A .closed)) C .closed κ) η) ↔
      (OneClass Ψ' Ψ C .closed ∧
        ∀ κ, Clause.Variant (Execution.resolvent (Sum.elim Ψ' Ψ) C .closed κ) η) :=
  Staging.oneClass_variant_iff_closed hAC hpriv η

/-- **⊥fin on sets is invariant under staging, under closure**, when no literal of `Ψ'` has a
symbol of `A`. -/
theorem finiteResolvents_staged_iff_closed (hAC : ∀ x, A x → C x)
    (hpriv : Staging.Private Ψ' A) :
    FiniteResolvents Ψ' (Execution.resolvent Ψ A .closed) C .closed ↔
      FiniteResolvents Ψ' Ψ C .closed :=
  (Staging.sameResolvents_closed hAC hpriv).finiteResolvents_iff

/-- **⊥1 on sets is invariant under staging, under closure**, when no literal of `Ψ'` has a
symbol of `A`. -/
theorem oneResolvent_staged_iff_closed (hAC : ∀ x, A x → C x) (hpriv : Staging.Private Ψ' A) :
    OneResolvent Ψ' (Execution.resolvent Ψ A .closed) C .closed ↔
      OneResolvent Ψ' Ψ C .closed :=
  (Staging.sameResolvents_closed hAC hpriv).oneResolvent_iff

/-- **Uniqueness of a resolvent, a given one, is invariant under staging, under closure**, when
no literal of `Ψ'` has a symbol of `A`: some class, and the resolvent of each is a variant of
`η`. -/
theorem oneResolvent_variant_staged_iff_closed (hAC : ∀ x, A x → C x)
    (hpriv : Staging.Private Ψ' A) (η : Clause Symbol) :
    (Nonempty (Execution (Sum.elim Ψ' (Execution.resolvent Ψ A .closed)) C .closed) ∧
        ∀ κ, Clause.Variant
          (Execution.resolvent (Sum.elim Ψ' (Execution.resolvent Ψ A .closed)) C .closed κ) η) ↔
      (Nonempty (Execution (Sum.elim Ψ' Ψ) C .closed) ∧
        ∀ κ, Clause.Variant (Execution.resolvent (Sum.elim Ψ' Ψ) C .closed κ) η) :=
  (Staging.sameResolvents_closed hAC hpriv).oneResolvent_variant_iff

end Closed

/-! ### Structural maximality -/

section Maximal

variable {A : Symbol → Prop}

/-- **⊥fin on counts is invariant under staging, under structural maximality**, with (Sep), (L1)
and (L2). -/
theorem finiteClasses_staged_iff_maximal (hsep : Staging.Separated Ψ' Ψ A)
    (hL1 : Staging.KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : Staging.FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) :
    FiniteClasses Ψ' (Execution.resolvent Ψ A .maximal) A .maximal ↔
      FiniteClasses Ψ' Ψ A .maximal :=
  Staging.finiteClasses_iff_maximal hsep hL1 hL2

/-- **⊥1 on counts is invariant under staging, under structural maximality**, with (Sep), (L1)
and (L2). -/
theorem oneClass_staged_iff_maximal (hsep : Staging.Separated Ψ' Ψ A)
    (hL1 : Staging.KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : Staging.FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) :
    OneClass Ψ' (Execution.resolvent Ψ A .maximal) A .maximal ↔ OneClass Ψ' Ψ A .maximal :=
  Staging.oneClass_iff_maximal hsep hL1 hL2

/-- **Uniqueness of a class with a given resolvent is invariant under staging, under structural
maximality**, with (Sep), (L1) and (L2). -/
theorem oneClass_variant_staged_iff_maximal (hsep : Staging.Separated Ψ' Ψ A)
    (hL1 : Staging.KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : Staging.FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) (η : Clause Symbol) :
    (OneClass Ψ' (Execution.resolvent Ψ A .maximal) A .maximal ∧
        ∀ κ, Clause.Variant
          (Execution.resolvent (Sum.elim Ψ' (Execution.resolvent Ψ A .maximal)) A .maximal κ)
          η) ↔
      (OneClass Ψ' Ψ A .maximal ∧
        ∀ κ, Clause.Variant (Execution.resolvent (Sum.elim Ψ' Ψ) A .maximal κ) η) :=
  Staging.oneClass_variant_iff_maximal hsep hL1 hL2 η

/-- **⊥fin on sets is invariant under staging, under structural maximality**, with (Sep), (L1)
and (L2). -/
theorem finiteResolvents_staged_iff_maximal (hsep : Staging.Separated Ψ' Ψ A)
    (hL1 : Staging.KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : Staging.FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) :
    FiniteResolvents Ψ' (Execution.resolvent Ψ A .maximal) A .maximal ↔
      FiniteResolvents Ψ' Ψ A .maximal :=
  (Staging.sameResolvents_maximal hsep hL1 hL2).finiteResolvents_iff

/-- **⊥1 on sets is invariant under staging, under structural maximality**, with (Sep), (L1)
and (L2). -/
theorem oneResolvent_staged_iff_maximal (hsep : Staging.Separated Ψ' Ψ A)
    (hL1 : Staging.KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : Staging.FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) :
    OneResolvent Ψ' (Execution.resolvent Ψ A .maximal) A .maximal ↔
      OneResolvent Ψ' Ψ A .maximal :=
  (Staging.sameResolvents_maximal hsep hL1 hL2).oneResolvent_iff

/-- **Uniqueness of a resolvent, a given one, is invariant under staging, under structural
maximality**, with (Sep), (L1) and (L2). -/
theorem oneResolvent_variant_staged_iff_maximal (hsep : Staging.Separated Ψ' Ψ A)
    (hL1 : Staging.KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : Staging.FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) (η : Clause Symbol) :
    (Nonempty (Execution (Sum.elim Ψ' (Execution.resolvent Ψ A .maximal)) A .maximal) ∧
        ∀ κ, Clause.Variant
          (Execution.resolvent (Sum.elim Ψ' (Execution.resolvent Ψ A .maximal)) A .maximal κ)
          η) ↔
      (Nonempty (Execution (Sum.elim Ψ' Ψ) A .maximal) ∧
        ∀ κ, Clause.Variant (Execution.resolvent (Sum.elim Ψ' Ψ) A .maximal κ) η) :=
  (Staging.sameResolvents_maximal hsep hL1 hL2).oneResolvent_variant_iff

end Maximal

end Orthogonal

end TranscendentalSyntax
