import TranscendentalSyntax.Staging.Surjection
import TranscendentalSyntax.Execution.Readings

/-!
# Counting under staging: the same resolvents, and no more direct classes per resolvent

Expansion maps the classes of the staged execution onto those of the direct execution and keeps
resolvents up to variants (`Staging/Surjection.lean`). This module draws the consequences for
the two readings of an equality of executions (`Execution/Readings.lean`), for both completions:

* **Closure.** The first stage is closed on `A`, the second is closed on `C ⊇ A`, and no literal of
  the rest `Ψ'` has a symbol of `A` (`Private Ψ' A`).
* **Structural maximality.** Both stages are structurally maximal on `A`, under the paper's
  conditions (Sep), (L1) and (L2) (`Separated`, `KeepsPartners`, `FindsPartners`).

What is proved, in each case:

1. **The same resolvents** (`sameResolvents_closed`, `sameResolvents_maximal`). Each staged class
   has a direct class with a variant resolvent, its expansion; each direct class has a staged
   class with a variant resolvent, one that expands to it. For every clause `η`, expansion maps
   the staged classes whose resolvent is a variant of `η` onto the direct ones
   (`exists_surjective_with_closed`, `exists_surjective_with_maximal`).
2. **No more direct classes than staged ones, for each resolvent.**
   * Expansion on classes has a section that is injective and keeps resolvents up to variants
     (`exists_section_closed`, `exists_section_maximal`).
   * For every clause `η`, the section restricts to an injection from the direct classes whose
     resolvent is a variant of `η` to the staged classes whose resolvent is a variant of `η`
     (`exists_injective_with_closed`, `exists_injective_with_maximal`). This holds whether these
     classes are finitely or infinitely many.
   * In counts: if exactly `n` direct classes and exactly `m` staged classes have a resolvent that
     is a variant of `η`, then `n ≤ m` (`exactlyWith_le_closed`, `exactlyWith_le_maximal`). If
     exactly `m` staged classes do, then exactly `n` direct classes do, for some `n ≤ m`
     (`exists_exactlyWith_le_closed`, `exists_exactlyWith_le_maximal`).

**Closure with no privacy.** Under closure, half of item 1 holds without `Private Ψ' A`: each
staged class has a direct class with a variant resolvent, its expansion, so staging adds no
resolvent (`exists_variant_direct_closed`). Privacy is needed for the other half: without it,
staging can lose a resolvent, as in `Examples/Staging/Stranding.lean` and in the example on sets of
`Examples/Staging/ClosedCompetition.lean`.

The arguments are about families of clauses, and hold for every surjection of indices under which
corresponding clauses are variants (`Readings.sameClauses_of_surjective`,
`Readings.exists_surjective_with`, `Readings.exists_section_of_surjective`,
`Readings.exists_injective_with`,
`Readings.ExactlyWith.le_of_injective`, `Readings.ExactlyWith.exists_le_of_surjective`).

Sources. This is the paper's Corollary 4.8 (`cor:surjection`, item F38 of its appendix on Lean
declarations), items 1 and 2, stated there for its star bracketing: "Assume (Sep), (L1) and (L2).
For an entry `η`, let `S_η` and `U_η` be the sets of staged and of union classes with entry `η`.
(1) `U ≃_E S`: the sets of entries are equal. (2) `|S_η| ≥ |U_η|` for every entry `η`, an inequality
of cardinals, finite or countably infinite." An entry is a clause up to variants, and `≃_E` between
executions is `Execution.SameResolvents`. The paper obtains item 2 from a section of the surjection
chosen without the axiom of choice, its constellations being countable; here programmes may be
indexed by any type, and the section is chosen with `Classical.choose`. Item 3, under (Rig), needs
expansion to be injective; it is proved in `Staging/FiniteCase.lean` (`sameCounts_maximal`,
`sameCounts_closed`).

The closure case serves item 3 of §4.2 of the design note (`docs/reconstruction.md`). It needs
neither (Sep) nor (L1) nor (L2): privacy of the first-stage symbols replaces them, and the second
stage may select more symbols than the first.
-/

namespace TranscendentalSyntax

universe u u' v w w'

variable {Symbol : Type v}

namespace Readings

variable {κ : Type w} {κ' : Type w'} {F : κ → Clause Symbol} {F' : κ' → Clause Symbol}

/-- Every list has a list without repetitions with the same members. -/
private theorem exists_nodup_mem_iff {α : Type _} :
    ∀ L : List α, ∃ M : List α, M.Nodup ∧ ∀ a, a ∈ M ↔ a ∈ L
  | [] => ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | a :: L => by
      classical
      obtain ⟨M, hM, hmem⟩ := exists_nodup_mem_iff L
      by_cases ha : a ∈ M
      · refine ⟨M, hM, fun b => ?_⟩
        rw [List.mem_cons, ← hmem]
        constructor
        · exact Or.inr
        · rintro (rfl | hb)
          · exact ha
          · exact hb
      · refine ⟨a :: M, List.nodup_cons.2 ⟨ha, hM⟩, fun b => ?_⟩
        rw [List.mem_cons, List.mem_cons, hmem]

/-- **A surjection under which corresponding clauses are variants gives the same clauses.** -/
theorem sameClauses_of_surjective (f : κ → κ') (hf : Function.Surjective f)
    (hv : ∀ k, Clause.Variant (F' (f k)) (F k)) : SameClauses F F' := by
  refine ⟨fun k => ⟨f k, (hv k).symm⟩, fun k' => ?_⟩
  obtain ⟨k, rfl⟩ := hf k'
  exact ⟨k, hv k⟩

/-- **A surjection under which corresponding clauses are variants has a section**: an injection
back, under which corresponding clauses are variants. -/
theorem exists_section_of_surjective (f : κ → κ') (hf : Function.Surjective f)
    (hv : ∀ k, Clause.Variant (F' (f k)) (F k)) :
    ∃ g : κ' → κ, (∀ k', f (g k') = k') ∧ Function.Injective g ∧
      ∀ k', Clause.Variant (F (g k')) (F' k') := by
  refine ⟨fun k' => Classical.choose (hf k'), fun k' => Classical.choose_spec (hf k'),
    fun a b hab => ?_, fun k' => ?_⟩
  · have hab : Classical.choose (hf a) = Classical.choose (hf b) := hab
    calc a = f (Classical.choose (hf a)) := (Classical.choose_spec (hf a)).symm
      _ = f (Classical.choose (hf b)) := congrArg f hab
      _ = b := Classical.choose_spec (hf b)
  · have h := hv (Classical.choose (hf k'))
    rw [Classical.choose_spec (hf k')] at h
    exact h.symm

/-- **A surjection under which corresponding clauses are variants restricts, for every clause `η`,
to a surjection between the indices that carry a variant of `η`.** -/
theorem exists_surjective_with (f : κ → κ') (hf : Function.Surjective f)
    (hv : ∀ k, Clause.Variant (F' (f k)) (F k)) (η : Clause Symbol) :
    ∃ h : {k // Clause.Variant (F k) η} → {k' // Clause.Variant (F' k') η},
      Function.Surjective h ∧ ∀ k, (h k).1 = f k.1 := by
  refine ⟨fun k => ⟨f k.1, (hv k.1).trans k.2⟩, fun k' => ?_, fun _ => rfl⟩
  obtain ⟨k, hk⟩ := hf k'.1
  have hkη : Clause.Variant (F k) η := by
    have h := (hv k).symm
    rw [hk] at h
    exact h.trans k'.2
  exact ⟨⟨k, hkη⟩, Subtype.ext hk⟩

/-- **An injection under which corresponding clauses are variants restricts, for every clause
`η`, to an injection between the indices that carry a variant of `η`.** -/
theorem exists_injective_with (g : κ' → κ) (hg : Function.Injective g)
    (hv : ∀ k', Clause.Variant (F (g k')) (F' k')) (η : Clause Symbol) :
    ∃ h : {k' // Clause.Variant (F' k') η} → {k // Clause.Variant (F k) η},
      Function.Injective h ∧ ∀ k', (h k').1 = g k'.1 :=
  ⟨fun k' => ⟨g k'.1, (hv k'.1).trans k'.2⟩,
    fun _ _ hab => Subtype.ext (hg (congrArg Subtype.val hab)), fun _ => rfl⟩

/-- **Under an injection that keeps clauses up to variants, no more indices of its source than of
its target carry a variant of a clause.** -/
theorem ExactlyWith.le_of_injective (g : κ' → κ) (hg : Function.Injective g)
    (hv : ∀ k', Clause.Variant (F (g k')) (F' k')) {η : Clause Symbol} {n m : Nat}
    (h' : ExactlyWith F' η n) (h : ExactlyWith F η m) : n ≤ m := by
  obtain ⟨L', hL', rfl, hmem'⟩ := h'
  obtain ⟨L, -, rfl, hmem⟩ := h
  have hnd : (L'.map g).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hL'.imp fun hab e => hab (hg e)
  have hsub : L'.map g ⊆ L := by
    intro k hk
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    exact (hmem _).1 ((hv k').trans ((hmem' k').2 hk'))
  simpa using hnd.length_le_of_subset hsub

/-- **Under a surjection that keeps clauses up to variants, if exactly `m` indices of its source
carry a variant of a clause, then exactly `n` indices of its target do, for some `n ≤ m`.** -/
theorem ExactlyWith.exists_le_of_surjective (f : κ → κ') (hf : Function.Surjective f)
    (hv : ∀ k, Clause.Variant (F' (f k)) (F k)) {η : Clause Symbol} {m : Nat}
    (h : ExactlyWith F η m) : ∃ n ≤ m, ExactlyWith F' η n := by
  classical
  obtain ⟨L, -, rfl, hmem⟩ := h
  obtain ⟨M, hM, hMmem⟩ :=
    exists_nodup_mem_iff ((L.map f).filter fun k' => decide (Clause.Variant (F' k') η))
  refine ⟨M.length, ?_, M, hM, rfl, fun k' => ?_⟩
  · have hsub : M ⊆ L.map f := fun k' hk' => (List.mem_filter.1 ((hMmem k').1 hk')).1
    simpa using hM.length_le_of_subset hsub
  · rw [hMmem, List.mem_filter, decide_eq_true_iff]
    constructor
    · intro hk'
      obtain ⟨k, rfl⟩ := hf k'
      exact ⟨List.mem_map_of_mem ((hmem k).1 ((hv k).symm.trans hk')), hk'⟩
    · exact fun h => h.2

end Readings

namespace Staging

variable {ι : Type u} {ι' : Type u'} [DecidableEq Symbol]
  {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}

/-! ### Closure -/

section Closed

variable {A C : Symbol → Prop}

/-- **Under closure, staging adds no resolvent.** When the first stage is closed on `A` and the
second is closed on `C ⊇ A`, the resolvent of each staged class is a variant of the resolvent of a
direct class: the class of its expansion. This needs no privacy: `Private Ψ' A` is not assumed.
Without it, a direct class may have no staged class with a variant resolvent, which is why
`sameResolvents_closed` assumes it. -/
theorem exists_variant_direct_closed (hAC : ∀ x, A x → C x)
    (κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed) :
    ∃ κ' : Execution (direct Ψ' Ψ) C .closed,
      Clause.Variant (Execution.resolvent _ C .closed κ)
        (Execution.resolvent (direct Ψ' Ψ) C .closed κ') :=
  ⟨expandClosed hAC κ, (resolvent_expandClosed hAC κ).symm⟩

/-- **Corollary 4.8, item 1, closure.** When the first stage is closed on `A`, the second is
closed on `C ⊇ A` and no literal of `Ψ'` has a symbol of `A`, the staged and direct executions
have the same resolvents. -/
theorem sameResolvents_closed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A) :
    Execution.SameResolvents (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed
      (direct Ψ' Ψ) C .closed :=
  Readings.sameClauses_of_surjective (expandClosed hAC) (expandClosed_surjective hAC hpriv)
    (resolvent_expandClosed hAC)

/-- **Corollary 4.8, closure: expansion for each resolvent.** For every clause `η`, expansion maps
the staged classes whose resolvent is a variant of `η` onto the direct classes whose resolvent is a
variant of `η`. -/
theorem exists_surjective_with_closed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A)
    (η : Clause Symbol) :
    ∃ g : {κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed //
          Clause.Variant (Execution.resolvent _ C .closed κ) η} →
        {κ : Execution (direct Ψ' Ψ) C .closed //
          Clause.Variant (Execution.resolvent _ C .closed κ) η},
      Function.Surjective g ∧ ∀ κ, (g κ).1 = expandClosed hAC κ.1 :=
  Readings.exists_surjective_with (expandClosed hAC) (expandClosed_surjective hAC hpriv)
    (resolvent_expandClosed hAC) η

/-- **Corollary 4.8, item 2, closure: a section.** Expansion on classes has a section that is
injective and keeps resolvents up to variants. -/
theorem exists_section_closed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A) :
    ∃ g : Execution (direct Ψ' Ψ) C .closed →
        Execution (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed,
      (∀ κ, expandClosed hAC (g κ) = κ) ∧ Function.Injective g ∧
        ∀ κ, Clause.Variant (Execution.resolvent _ C .closed (g κ))
          (Execution.resolvent (direct Ψ' Ψ) C .closed κ) :=
  Readings.exists_section_of_surjective (expandClosed hAC) (expandClosed_surjective hAC hpriv)
    (resolvent_expandClosed hAC)

/-- **Corollary 4.8, item 2, closure.** For every clause `η`, an injection from the direct classes
whose resolvent is a variant of `η` to the staged classes whose resolvent is a variant of `η`. -/
theorem exists_injective_with_closed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A)
    (η : Clause Symbol) :
    ∃ g : {κ : Execution (direct Ψ' Ψ) C .closed //
          Clause.Variant (Execution.resolvent _ C .closed κ) η} →
        {κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed //
          Clause.Variant (Execution.resolvent _ C .closed κ) η},
      Function.Injective g := by
  obtain ⟨g, -, hg, hv⟩ := exists_section_closed (Ψ := Ψ) hAC hpriv
  obtain ⟨h, hh, -⟩ := Readings.exists_injective_with g hg hv η
  exact ⟨h, hh⟩

/-- **Corollary 4.8, item 2, closure, in counts.** If exactly `n` direct classes and exactly `m`
staged classes have a resolvent that is a variant of `η`, then `n ≤ m`. -/
theorem exactlyWith_le_closed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A)
    {η : Clause Symbol} {n m : Nat}
    (hU : Execution.ExactlyWith (direct Ψ' Ψ) C .closed η n)
    (hS : Execution.ExactlyWith (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed η m) :
    n ≤ m := by
  obtain ⟨g, -, hg, hv⟩ := exists_section_closed (Ψ := Ψ) hAC hpriv
  exact Readings.ExactlyWith.le_of_injective g hg hv hU hS

/-- **Corollary 4.8, item 2, closure, in counts.** If exactly `m` staged classes have a resolvent
that is a variant of `η`, then exactly `n` direct classes do, for some `n ≤ m`. -/
theorem exists_exactlyWith_le_closed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A)
    {η : Clause Symbol} {m : Nat}
    (hS : Execution.ExactlyWith (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed η m) :
    ∃ n ≤ m, Execution.ExactlyWith (direct Ψ' Ψ) C .closed η n :=
  Readings.ExactlyWith.exists_le_of_surjective (expandClosed hAC)
    (expandClosed_surjective hAC hpriv) (resolvent_expandClosed hAC) hS

end Closed

/-! ### Structural maximality -/

section Maximal

variable {A : Symbol → Prop}

/-- **Corollary 4.8, item 1, structural maximality.** Under (Sep), (L1) and (L2), with both stages
structurally maximal on `A`, the staged and direct executions have the same resolvents. -/
theorem sameResolvents_maximal (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) :
    Execution.SameResolvents (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal
      (direct Ψ' Ψ) A .maximal :=
  Readings.sameClauses_of_surjective (expandMaximal hL1 hL2)
    (expandMaximal_surjective hsep hL1 hL2) (resolvent_expandMaximal hL1 hL2)

/-- **Corollary 4.8, structural maximality: expansion for each resolvent.** Under (Sep), (L1) and
(L2), for every clause `η`, expansion maps the staged classes whose resolvent is a variant of `η`
onto the direct classes whose resolvent is a variant of `η`. -/
theorem exists_surjective_with_maximal (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) (η : Clause Symbol) :
    ∃ g : {κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal //
          Clause.Variant (Execution.resolvent _ A .maximal κ) η} →
        {κ : Execution (direct Ψ' Ψ) A .maximal //
          Clause.Variant (Execution.resolvent _ A .maximal κ) η},
      Function.Surjective g ∧ ∀ κ, (g κ).1 = expandMaximal hL1 hL2 κ.1 :=
  Readings.exists_surjective_with (expandMaximal hL1 hL2) (expandMaximal_surjective hsep hL1 hL2)
    (resolvent_expandMaximal hL1 hL2) η

/-- **Corollary 4.8, item 2, structural maximality: a section.** Under (Sep), (L1) and (L2),
expansion on classes has a section that is injective and keeps resolvents up to variants. -/
theorem exists_section_maximal (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) :
    ∃ g : Execution (direct Ψ' Ψ) A .maximal →
        Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal,
      (∀ κ, expandMaximal hL1 hL2 (g κ) = κ) ∧ Function.Injective g ∧
        ∀ κ, Clause.Variant (Execution.resolvent _ A .maximal (g κ))
          (Execution.resolvent (direct Ψ' Ψ) A .maximal κ) :=
  Readings.exists_section_of_surjective (expandMaximal hL1 hL2)
    (expandMaximal_surjective hsep hL1 hL2) (resolvent_expandMaximal hL1 hL2)

/-- **Corollary 4.8, item 2, structural maximality.** Under (Sep), (L1) and (L2), for every clause
`η`, an injection from the direct classes whose resolvent is a variant of `η` to the staged
classes whose resolvent is a variant of `η`. -/
theorem exists_injective_with_maximal (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) (η : Clause Symbol) :
    ∃ g : {κ : Execution (direct Ψ' Ψ) A .maximal //
          Clause.Variant (Execution.resolvent _ A .maximal κ) η} →
        {κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal //
          Clause.Variant (Execution.resolvent _ A .maximal κ) η},
      Function.Injective g := by
  obtain ⟨g, -, hg, hv⟩ := exists_section_maximal hsep hL1 hL2
  obtain ⟨h, hh, -⟩ := Readings.exists_injective_with g hg hv η
  exact ⟨h, hh⟩

/-- **Corollary 4.8, item 2, structural maximality, in counts.** Under (Sep), (L1) and (L2), if
exactly `n` direct classes and exactly `m` staged classes have a resolvent that is a variant of
`η`, then `n ≤ m`. -/
theorem exactlyWith_le_maximal (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) {η : Clause Symbol} {n m : Nat}
    (hU : Execution.ExactlyWith (direct Ψ' Ψ) A .maximal η n)
    (hS : Execution.ExactlyWith (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal η m) :
    n ≤ m := by
  obtain ⟨g, -, hg, hv⟩ := exists_section_maximal hsep hL1 hL2
  exact Readings.ExactlyWith.le_of_injective g hg hv hU hS

/-- **Corollary 4.8, item 2, structural maximality, in counts.** Under (Sep), (L1) and (L2), if
exactly `m` staged classes have a resolvent that is a variant of `η`, then exactly `n` direct
classes do, for some `n ≤ m`. -/
theorem exists_exactlyWith_le_maximal (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) {η : Clause Symbol} {m : Nat}
    (hS : Execution.ExactlyWith (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal η m) :
    ∃ n ≤ m, Execution.ExactlyWith (direct Ψ' Ψ) A .maximal η n :=
  Readings.ExactlyWith.exists_le_of_surjective (expandMaximal hL1 hL2)
    (expandMaximal_surjective hsep hL1 hL2) (resolvent_expandMaximal hL1 hL2) hS

end Maximal

end Staging

end TranscendentalSyntax
