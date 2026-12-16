import TranscendentalSyntax.Staging.Counting
import TranscendentalSyntax.Staging.Injectivity
import TranscendentalSyntax.Staging.Rigidity
import TranscendentalSyntax.Execution.Covers
import TranscendentalSyntax.Execution.Readings
import TranscendentalSyntax.Execution.Reindexing

/-!
# The finite case: the same counts under staging

Expansion maps the classes of the staged execution onto those of the direct execution, keeping
resolvents up to variants (`Staging/Surjection.lean`); under (Rig) it is one-to-one
(`Staging/Injectivity.lean`). When the first stage or the direct execution has finitely many
classes, (Rig) holds (`Staging/Rigidity.lean`). This module draws the consequences for the
number of classes, for two completions:

* **Closure.** The first stage is closed on `A`, the second is closed on `C ⊇ A`, and no literal of
  the rest `Ψ'` has a symbol of `A` (`Private Ψ' A`).
* **Structural maximality.** Both stages are structurally maximal on `A`, under the paper's
  conditions (Sep), (L1) and (L2) (`Separated`, `KeepsPartners`, `FindsPartners`).

In each case:

1. **(Rig) gives the same counts** (`sameCounts_closed`, `sameCounts_maximal`). Clause by clause:
   for every clause `η`, expansion restricts to a bijection from the staged classes whose
   resolvent is a variant of `η` onto the direct ones (`exists_bijective_with_closed`,
   `exists_bijective_with_maximal`).
2. **Finitely many classes give the same counts**, when the first stage or the direct execution
   has finitely many classes (`sameCounts_closed_of_finiteClasses`,
   `sameCounts_maximal_of_finiteClasses`), and the same bijections clause by clause
   (`exists_bijective_with_closed_of_finiteClasses`,
   `exists_bijective_with_maximal_of_finiteClasses`).
3. **Counting under staging.**
   * The staged execution has finitely many classes exactly when the direct one has
     (`finiteClasses_iff_closed`, `finiteClasses_iff_maximal`). From the staged side, expansion is
     onto (`finiteClasses_direct_of_staged_closed`, `finiteClasses_direct_of_staged_maximal`);
     from the direct side, (Rig) holds and expansion is one-to-one.
   * If either side has finitely many classes, every accepted direct interaction is a tree
     (`isTree_of_finiteClasses_closed`, `isTree_of_finiteClasses_maximal`), and expansion on
     classes is a bijection (`bijective_of_finiteClasses_closed`,
     `bijective_of_finiteClasses_maximal`).
   * The staged execution has exactly one class exactly when the direct one has
     (`oneClass_iff_closed`, `oneClass_iff_maximal`), and exactly one class whose resolvent is a
     variant of a given clause exactly when the direct one has (`oneClass_variant_iff_closed`,
     `oneClass_variant_iff_maximal`).

The counts travel along maps of classes. Finitely many classes and exactly one class pass along any
surjection of executions (`Execution.FiniteClasses.of_surjective`,
`Execution.OneClass.of_surjective`), so in both directions between executions with the same counts
(`Execution.SameCounts.finiteClasses_iff`, `Execution.SameCounts.oneClass_iff`). A bijection of
indices that keeps clauses up to variants restricts, for every clause `η`, to a bijection between
the indices whose clause is a variant of `η` (`Readings.exists_bijective_with`).

Sources.
* The paper's Corollary 4.8 (`cor:surjection`, item F38 of its appendix on Lean declarations),
  item 3: "If (Rig) holds, `U ≃_# S`." Items 1 and 2 are in `Staging/Counting.lean`.
* The paper's Corollary 4.13 (`cor:finite`, item F42): "Assume (Sep), (L1) and (L2). If `Ex(Ψ)` or
  `Ex(Ψ' ⊎ Ψ)` has finitely many classes, then `U ≃_# S`." Its proof combines Proposition 4.12
  (`prop:rig-finite`, item F41) with Theorem 4.7 (`thm:surjection`, item F37). The paper records
  F42 as a bijection from `S_η` onto `U_η` for every entry `η`, which is
  `exists_bijective_with_maximal_of_finiteClasses`.
* The design note (`docs/reconstruction.md`), §4.2, item 3, counting under closure: "If either side
  is finite, every direct class is a tree and expansion is a bijection. So ⊥fin and ⊥1 are
  invariant under staging." The tests are in `Sources/Tests/Staging.lean`.

`≃_#` between executions is `Execution.SameCounts`, and an entry is a clause up to variants. The
paper states its results for its star bracketing, structural maximality on all symbols. Under
closure, none of (Sep), (L1) and (L2) is assumed: privacy of the first-stage symbols replaces them,
and the second stage may select more symbols than the first.

§4.2, item 3 also says that expansion has finitely many staged classes over each direct class.
That is the paper's Proposition 4.10 (`prop:split`), item 2, proved in `Staging/Fibres.lean`
(`exists_list_of_expandMaximal_eq`, `exists_list_of_expandClosed_eq`).
-/

namespace TranscendentalSyntax

universe u u' v w w'

variable {Symbol : Type v}

namespace Readings

variable {κ : Type w} {κ' : Type w'} {F : κ → Clause Symbol} {F' : κ' → Clause Symbol}

/-- **A bijection, clause by clause.** A bijection of indices under which corresponding clauses are
variants restricts, for every clause `η`, to a bijection between the indices that carry a variant
of `η`. -/
theorem exists_bijective_with (f : κ → κ') (hfi : Function.Injective f)
    (hfs : Function.Surjective f) (hv : ∀ k, Clause.Variant (F' (f k)) (F k)) (η : Clause Symbol) :
    ∃ g : {k // Clause.Variant (F k) η} → {k' // Clause.Variant (F' k') η},
      Function.Injective g ∧ Function.Surjective g ∧ ∀ k, (g k).1 = f k.1 := by
  obtain ⟨g, hgs, hg⟩ := exists_surjective_with f hfs hv η
  refine ⟨g, fun a b hab => Subtype.ext (hfi ?_), hgs, hg⟩
  rw [← hg a, ← hg b, hab]

end Readings

namespace Execution

variable {ι : Type u} {ι' : Type u'} {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion}
  {P' : ι' → Clause Symbol} {A' : Symbol → Prop} {c' : Completion}

/-- **Finitely many classes pass along a surjection**: if a map of executions is onto and its source
has finitely many classes, so has its target. -/
theorem FiniteClasses.of_surjective (f : Execution P A c → Execution P' A' c')
    (hf : Function.Surjective f) (h : FiniteClasses P A c) : FiniteClasses P' A' c' := by
  obtain ⟨L, hacc, hL⟩ := (finiteClasses_iff_accepted P A c).1 h
  refine ⟨L.attach.map fun δ => rep P' A' c' (f (mk P A c δ.1 (hacc δ.1 δ.2))),
    fun δ' hδ' => ?_⟩
  obtain ⟨κ, hκ⟩ := hf (mk P' A' c' δ' hδ')
  induction κ using Quotient.inductionOn with
  | h ε =>
    obtain ⟨δ₀, hδ₀, hiso⟩ := hL ε.1 ε.2
    have he : mk P A c ε.1 ε.2 = mk P A c δ₀ (hacc δ₀ hδ₀) := (mk_eq_mk_iff ε.2 _).2 hiso
    have hfδ : f (mk P A c δ₀ (hacc δ₀ hδ₀)) = mk P' A' c' δ' hδ' := by
      rw [← he]
      exact hκ
    refine ⟨rep P' A' c' (f (mk P A c δ₀ (hacc δ₀ hδ₀))),
      List.mem_map.2 ⟨⟨δ₀, hδ₀⟩, List.mem_attach _ _, rfl⟩, ?_⟩
    rw [hfδ]
    exact isomorphic_rep P' A' c' δ' hδ'

/-- **Exactly one class passes along a surjection**: if a map of executions is onto and its source
has exactly one class, so has its target. -/
theorem OneClass.of_surjective (f : Execution P A c → Execution P' A' c')
    (hf : Function.Surjective f) (h : OneClass P A c) : OneClass P' A' c' := by
  obtain ⟨δ, hδ, hall⟩ := h
  refine ⟨rep P' A' c' (f (mk P A c δ hδ)), rep_accepted _ _ _ _, fun δ' hδ' => ?_⟩
  obtain ⟨κ, hκ⟩ := hf (mk P' A' c' δ' hδ')
  have hκδ : κ = mk P A c δ hδ := by
    induction κ using Quotient.inductionOn with
    | h ε => exact (mk_eq_mk_iff ε.2 hδ).2 (hall ε.1 ε.2).symm
  rw [hκδ] at hκ
  rw [hκ]
  exact (isomorphic_rep P' A' c' δ' hδ').symm

variable [DecidableEq Symbol]

/-- **The same counts keep finitely many classes**, in both directions. -/
theorem SameCounts.finiteClasses_iff (h : SameCounts P A c P' A' c') :
    FiniteClasses P A c ↔ FiniteClasses P' A' c' := by
  obtain ⟨m⟩ := h
  exact ⟨FiniteClasses.of_surjective m.toFun m.toFun_surjective,
    FiniteClasses.of_surjective m.invFun m.symm.toFun_surjective⟩

/-- **The same counts keep exactly one class**, in both directions. -/
theorem SameCounts.oneClass_iff (h : SameCounts P A c P' A' c') :
    OneClass P A c ↔ OneClass P' A' c' := by
  obtain ⟨m⟩ := h
  exact ⟨OneClass.of_surjective m.toFun m.toFun_surjective,
    OneClass.of_surjective m.invFun m.symm.toFun_surjective⟩

end Execution

namespace Staging

variable {ι : Type u} {ι' : Type u'} [DecidableEq Symbol]
  {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}

/-! ### Closure -/

section Closed

variable {A C : Symbol → Prop}

/-- When the staged execution has finitely many classes, so has the direct one: expansion is onto.
Closure, with `A` private to `Ψ`. -/
theorem finiteClasses_direct_of_staged_closed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A)
    (h : Execution.FiniteClasses (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed) :
    Execution.FiniteClasses (direct Ψ' Ψ) C .closed :=
  Execution.FiniteClasses.of_surjective (expandClosed hAC) (expandClosed_surjective hAC hpriv) h

/-- When the staged execution has exactly one class, so has the direct one: expansion is onto.
Closure, with `A` private to `Ψ`. -/
theorem oneClass_direct_of_staged_closed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A)
    (h : Execution.OneClass (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed) :
    Execution.OneClass (direct Ψ' Ψ) C .closed :=
  Execution.OneClass.of_surjective (expandClosed hAC) (expandClosed_surjective hAC hpriv) h

/-- **If either side has finitely many classes, every accepted direct interaction is a tree**
(§4.2, item 3). Closure, with `A` private to `Ψ`. -/
theorem isTree_of_finiteClasses_closed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A)
    (h : Execution.FiniteClasses (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed ∨
      Execution.FiniteClasses (direct Ψ' Ψ) C .closed)
    {δ : Interaction (ι' ⊕ ι)} (hδ : δ.Accepted (direct Ψ' Ψ) C .closed) : δ.IsTree := by
  rcases h with h | h
  · exact Execution.isTree_of_finiteClasses (finiteClasses_direct_of_staged_closed hAC hpriv h) hδ
  · exact Execution.isTree_of_finiteClasses h hδ

/-- **Corollary 4.8, item 3, closure.** Under (Rig), with the first stage closed on `A`, the
second closed on `C ⊇ A`, and `A` private to `Ψ`, the staged and direct executions have the same
counts. -/
theorem sameCounts_closed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A)
    (hrig : Rigid Ψ' Ψ (Execution.rep Ψ A .closed) C .closed) :
    Execution.SameCounts (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed
      (direct Ψ' Ψ) C .closed :=
  Execution.sameCounts_iff_exists_bijective.2 ⟨expandClosed hAC,
    (expandClosed_bijective hAC hpriv hrig).1, (expandClosed_bijective hAC hpriv hrig).2,
    fun κ => (resolvent_expandClosed hAC κ).symm⟩

/-- **Corollary 4.8, item 3, clause by clause, closure.** Under (Rig), for every clause `η`,
expansion restricts to a bijection from the staged classes whose resolvent is a variant of `η`
onto the direct ones. -/
theorem exists_bijective_with_closed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A)
    (hrig : Rigid Ψ' Ψ (Execution.rep Ψ A .closed) C .closed) (η : Clause Symbol) :
    ∃ g : {κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed //
          Clause.Variant (Execution.resolvent _ C .closed κ) η} →
        {κ : Execution (direct Ψ' Ψ) C .closed //
          Clause.Variant (Execution.resolvent _ C .closed κ) η},
      Function.Injective g ∧ Function.Surjective g ∧ ∀ κ, (g κ).1 = expandClosed hAC κ.1 :=
  Readings.exists_bijective_with (expandClosed hAC) (expandClosed_injective hAC hrig)
    (expandClosed_surjective hAC hpriv) (resolvent_expandClosed hAC) η

/-- **Corollary 4.13, closure.** When the first stage or the direct execution has finitely many
classes, the staged and direct executions have the same counts. Closure, with `A` private to
`Ψ`. -/
theorem sameCounts_closed_of_finiteClasses (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A)
    (h : Execution.FiniteClasses Ψ A .closed ∨ Execution.FiniteClasses (direct Ψ' Ψ) C .closed) :
    Execution.SameCounts (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed
      (direct Ψ' Ψ) C .closed := by
  refine sameCounts_closed hAC hpriv ?_
  rcases h with h | h
  · exact Rigid.of_finiteClasses h
  · exact Rigid.of_finiteClasses_direct_closed hAC h

/-- **Corollary 4.13, clause by clause, closure.** When the first stage or the direct execution has
finitely many classes, then for every clause `η`, expansion restricts to a bijection from the
staged classes whose resolvent is a variant of `η` onto the direct ones. -/
theorem exists_bijective_with_closed_of_finiteClasses (hAC : ∀ x, A x → C x)
    (hpriv : Private Ψ' A)
    (h : Execution.FiniteClasses Ψ A .closed ∨ Execution.FiniteClasses (direct Ψ' Ψ) C .closed)
    (η : Clause Symbol) :
    ∃ g : {κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed //
          Clause.Variant (Execution.resolvent _ C .closed κ) η} →
        {κ : Execution (direct Ψ' Ψ) C .closed //
          Clause.Variant (Execution.resolvent _ C .closed κ) η},
      Function.Injective g ∧ Function.Surjective g ∧ ∀ κ, (g κ).1 = expandClosed hAC κ.1 :=
  exists_bijective_with_closed hAC hpriv
    (h.elim Rigid.of_finiteClasses (Rigid.of_finiteClasses_direct_closed hAC)) η

/-- **The staged execution has finitely many classes exactly when the direct one has** (§4.2,
item 3). Closure, with `A` private to `Ψ`. -/
theorem finiteClasses_iff_closed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A) :
    Execution.FiniteClasses (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed ↔
      Execution.FiniteClasses (direct Ψ' Ψ) C .closed :=
  ⟨finiteClasses_direct_of_staged_closed hAC hpriv, fun h =>
    (sameCounts_closed_of_finiteClasses hAC hpriv (Or.inr h)).finiteClasses_iff.2 h⟩

/-- **If either side has finitely many classes, expansion on classes is a bijection** (§4.2,
item 3). Closure, with `A` private to `Ψ`. -/
theorem bijective_of_finiteClasses_closed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A)
    (h : Execution.FiniteClasses (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed ∨
      Execution.FiniteClasses (direct Ψ' Ψ) C .closed) :
    Function.Injective (expandClosed (Ψ' := Ψ') (Ψ := Ψ) hAC) ∧
      Function.Surjective (expandClosed (Ψ' := Ψ') (Ψ := Ψ) hAC) := by
  have hU : Execution.FiniteClasses (direct Ψ' Ψ) C .closed := by
    rcases h with h | h
    · exact finiteClasses_direct_of_staged_closed hAC hpriv h
    · exact h
  exact expandClosed_bijective hAC hpriv (Rigid.of_finiteClasses_direct_closed hAC hU)

/-- **The staged execution has exactly one class exactly when the direct one has** (§4.2,
item 3). Closure, with `A` private to `Ψ`. -/
theorem oneClass_iff_closed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A) :
    Execution.OneClass (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed ↔
      Execution.OneClass (direct Ψ' Ψ) C .closed := by
  refine ⟨oneClass_direct_of_staged_closed hAC hpriv, fun h => ?_⟩
  obtain ⟨δ, hδ, hall⟩ := h
  have hU : Execution.FiniteClasses (direct Ψ' Ψ) C .closed :=
    ⟨[δ], fun δ' hδ' => ⟨δ, List.mem_singleton_self _, (hall δ' hδ').symm⟩⟩
  exact (sameCounts_closed_of_finiteClasses hAC hpriv (Or.inr hU)).oneClass_iff.2 ⟨δ, hδ, hall⟩

/-- **Uniqueness with a given resolvent is invariant under staging** (the design's §2.8): the
staged execution has exactly one class, whose resolvent is a variant of `η`, exactly when the
direct one has. Closure, with `A` private to `Ψ`. -/
theorem oneClass_variant_iff_closed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A)
    (η : Clause Symbol) :
    (Execution.OneClass (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed ∧
        ∀ κ, Clause.Variant
          (Execution.resolvent (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed κ) η) ↔
      (Execution.OneClass (direct Ψ' Ψ) C .closed ∧
        ∀ κ, Clause.Variant (Execution.resolvent (direct Ψ' Ψ) C .closed κ) η) := by
  refine ⟨fun ⟨h1, hη⟩ => ⟨(oneClass_iff_closed hAC hpriv).1 h1, fun κ' => ?_⟩,
    fun ⟨h1, hη⟩ => ⟨(oneClass_iff_closed hAC hpriv).2 h1, fun κ =>
      (resolvent_expandClosed hAC κ).symm.trans (hη _)⟩⟩
  obtain ⟨κ, rfl⟩ := expandClosed_surjective hAC hpriv κ'
  exact (resolvent_expandClosed hAC κ).trans (hη κ)

end Closed

/-! ### Structural maximality -/

section Maximal

variable {A : Symbol → Prop}

/-- When the staged execution has finitely many classes, so has the direct one: expansion is onto.
Structural maximality, under (Sep), (L1) and (L2). -/
theorem finiteClasses_direct_of_staged_maximal (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (h : Execution.FiniteClasses (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal) :
    Execution.FiniteClasses (direct Ψ' Ψ) A .maximal :=
  Execution.FiniteClasses.of_surjective (expandMaximal hL1 hL2)
    (expandMaximal_surjective hsep hL1 hL2) h

/-- When the staged execution has exactly one class, so has the direct one: expansion is onto.
Structural maximality, under (Sep), (L1) and (L2). -/
theorem oneClass_direct_of_staged_maximal (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (h : Execution.OneClass (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal) :
    Execution.OneClass (direct Ψ' Ψ) A .maximal :=
  Execution.OneClass.of_surjective (expandMaximal hL1 hL2)
    (expandMaximal_surjective hsep hL1 hL2) h

/-- **If either side has finitely many classes, every accepted direct interaction is a tree.**
Structural maximality, under (Sep), (L1) and (L2). -/
theorem isTree_of_finiteClasses_maximal (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (h : Execution.FiniteClasses (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal ∨
      Execution.FiniteClasses (direct Ψ' Ψ) A .maximal)
    {δ : Interaction (ι' ⊕ ι)} (hδ : δ.Accepted (direct Ψ' Ψ) A .maximal) : δ.IsTree := by
  rcases h with h | h
  · exact Execution.isTree_of_finiteClasses
      (finiteClasses_direct_of_staged_maximal hsep hL1 hL2 h) hδ
  · exact Execution.isTree_of_finiteClasses h hδ

/-- **Corollary 4.8, item 3, structural maximality.** Under (Sep), (L1), (L2) and (Rig), with both
stages structurally maximal on `A`, the staged and direct executions have the same counts. -/
theorem sameCounts_maximal (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hrig : Rigid Ψ' Ψ (Execution.rep Ψ A .maximal) A .maximal) :
    Execution.SameCounts (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal
      (direct Ψ' Ψ) A .maximal :=
  Execution.sameCounts_iff_exists_bijective.2 ⟨expandMaximal hL1 hL2,
    (expandMaximal_bijective hsep hL1 hL2 hrig).1, (expandMaximal_bijective hsep hL1 hL2 hrig).2,
    fun κ => (resolvent_expandMaximal hL1 hL2 κ).symm⟩

/-- **Corollary 4.8, item 3, clause by clause, structural maximality.** Under (Sep), (L1), (L2) and
(Rig), for every clause `η`, expansion restricts to a bijection from the staged classes whose
resolvent is a variant of `η` onto the direct ones. -/
theorem exists_bijective_with_maximal (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hrig : Rigid Ψ' Ψ (Execution.rep Ψ A .maximal) A .maximal) (η : Clause Symbol) :
    ∃ g : {κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal //
          Clause.Variant (Execution.resolvent _ A .maximal κ) η} →
        {κ : Execution (direct Ψ' Ψ) A .maximal //
          Clause.Variant (Execution.resolvent _ A .maximal κ) η},
      Function.Injective g ∧ Function.Surjective g ∧ ∀ κ, (g κ).1 = expandMaximal hL1 hL2 κ.1 :=
  Readings.exists_bijective_with (expandMaximal hL1 hL2) (expandMaximal_injective hL1 hL2 hrig)
    (expandMaximal_surjective hsep hL1 hL2) (resolvent_expandMaximal hL1 hL2) η

/-- **Corollary 4.13** (`cor:finite`). Under (Sep), (L1) and (L2), when the first stage or the
direct execution has finitely many classes, the staged and direct executions have the same
counts. -/
theorem sameCounts_maximal_of_finiteClasses (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (h : Execution.FiniteClasses Ψ A .maximal ∨ Execution.FiniteClasses (direct Ψ' Ψ) A .maximal) :
    Execution.SameCounts (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal
      (direct Ψ' Ψ) A .maximal := by
  refine sameCounts_maximal hsep hL1 hL2 ?_
  rcases h with h | h
  · exact Rigid.of_finiteClasses h
  · exact Rigid.of_finiteClasses_direct_maximal hL1 hL2 h

/-- **Corollary 4.13, clause by clause**, as the paper records it (F42). Under (Sep), (L1) and (L2),
when the first stage or the direct execution has finitely many classes, then for every clause `η`,
expansion restricts to a bijection from the staged classes whose resolvent is a variant of `η`
onto the direct ones. -/
theorem exists_bijective_with_maximal_of_finiteClasses (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (h : Execution.FiniteClasses Ψ A .maximal ∨ Execution.FiniteClasses (direct Ψ' Ψ) A .maximal)
    (η : Clause Symbol) :
    ∃ g : {κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal //
          Clause.Variant (Execution.resolvent _ A .maximal κ) η} →
        {κ : Execution (direct Ψ' Ψ) A .maximal //
          Clause.Variant (Execution.resolvent _ A .maximal κ) η},
      Function.Injective g ∧ Function.Surjective g ∧ ∀ κ, (g κ).1 = expandMaximal hL1 hL2 κ.1 :=
  exists_bijective_with_maximal hsep hL1 hL2
    (h.elim Rigid.of_finiteClasses (Rigid.of_finiteClasses_direct_maximal hL1 hL2)) η

/-- **The staged execution has finitely many classes exactly when the direct one has.**
Structural maximality, under (Sep), (L1) and (L2). -/
theorem finiteClasses_iff_maximal (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) :
    Execution.FiniteClasses (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal ↔
      Execution.FiniteClasses (direct Ψ' Ψ) A .maximal :=
  ⟨finiteClasses_direct_of_staged_maximal hsep hL1 hL2, fun h =>
    (sameCounts_maximal_of_finiteClasses hsep hL1 hL2 (Or.inr h)).finiteClasses_iff.2 h⟩

/-- **If either side has finitely many classes, expansion on classes is a bijection.** Structural
maximality, under (Sep), (L1) and (L2). -/
theorem bijective_of_finiteClasses_maximal (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (h : Execution.FiniteClasses (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal ∨
      Execution.FiniteClasses (direct Ψ' Ψ) A .maximal) :
    Function.Injective (expandMaximal hL1 hL2) ∧ Function.Surjective (expandMaximal hL1 hL2) := by
  have hU : Execution.FiniteClasses (direct Ψ' Ψ) A .maximal := by
    rcases h with h | h
    · exact finiteClasses_direct_of_staged_maximal hsep hL1 hL2 h
    · exact h
  exact expandMaximal_bijective hsep hL1 hL2 (Rigid.of_finiteClasses_direct_maximal hL1 hL2 hU)

/-- **The staged execution has exactly one class exactly when the direct one has.** Structural
maximality, under (Sep), (L1) and (L2). -/
theorem oneClass_iff_maximal (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) :
    Execution.OneClass (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal ↔
      Execution.OneClass (direct Ψ' Ψ) A .maximal := by
  refine ⟨oneClass_direct_of_staged_maximal hsep hL1 hL2, fun h => ?_⟩
  obtain ⟨δ, hδ, hall⟩ := h
  have hU : Execution.FiniteClasses (direct Ψ' Ψ) A .maximal :=
    ⟨[δ], fun δ' hδ' => ⟨δ, List.mem_singleton_self _, (hall δ' hδ').symm⟩⟩
  exact (sameCounts_maximal_of_finiteClasses hsep hL1 hL2 (Or.inr hU)).oneClass_iff.2
    ⟨δ, hδ, hall⟩

/-- **Uniqueness with a given resolvent is invariant under staging**: the staged execution has
exactly one class, whose resolvent is a variant of `η`, exactly when the direct one has.
Structural maximality, under (Sep), (L1) and (L2). -/
theorem oneClass_variant_iff_maximal (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) (η : Clause Symbol) :
    (Execution.OneClass (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal ∧
        ∀ κ, Clause.Variant
          (Execution.resolvent (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal κ) η) ↔
      (Execution.OneClass (direct Ψ' Ψ) A .maximal ∧
        ∀ κ, Clause.Variant (Execution.resolvent (direct Ψ' Ψ) A .maximal κ) η) := by
  refine ⟨fun ⟨h1, hη⟩ => ⟨(oneClass_iff_maximal hsep hL1 hL2).1 h1, fun κ' => ?_⟩,
    fun ⟨h1, hη⟩ => ⟨(oneClass_iff_maximal hsep hL1 hL2).2 h1, fun κ =>
      (resolvent_expandMaximal hL1 hL2 κ).symm.trans (hη _)⟩⟩
  obtain ⟨κ, rfl⟩ := expandMaximal_surjective hsep hL1 hL2 κ'
  exact (resolvent_expandMaximal hL1 hL2 κ).trans (hη κ)

end Maximal

end Staging

end TranscendentalSyntax
