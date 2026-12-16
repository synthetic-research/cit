import TranscendentalSyntax.Execution.Degree
import TranscendentalSyntax.Staging.StagingBySymbols

/-!
# Staging when the first stage only renames

The old library's staging results under structural maximality, items F28 and F29 of the paper's
appendix on Lean declarations, restated in this library's terms and derived from the staging of
`Staging/StagingBySymbols.lean` and `Staging/MaximalStaging.lean`. The first stage executes
the symbols `A` of a programme `Φ`, and the second stage the symbols `B`.

The old library's two hypotheses, for the first stage on `A`:

* **Semantic separation** (`OnlyRenames Φ A B`): executing `A` only renames the unlinked literals
  with a symbol of `B`. In every interaction accepted on `A`, the item of the resolvent in the
  place of an unlinked literal `r` with a symbol of `B` and none of `A` is `r` renamed by an
  injective map of variables, which may depend on `r`.
* **Normalisation** (`EveryClauseInClass Φ A`): every clause of `Φ` is the clause of an instance
  of some interaction accepted on `A`.

Proved here:

* **They imply (Lc)** (`keepsPartnersInResolvents_of_onlyRenames`), the condition of the paper's
  Proposition 4.18. A literal of `Φ` with a symbol of `B` and none of `A` appears, renamed, in the
  resolvent of some class (`exists_rename_mem_resolvent`): its clause is in some class, where it is
  unlinked since links are on symbols of `A`. Renaming by an injective map keeps complementarity
  (`complementary_of_instances`, by the paper's Fact 2.3).
* **F28, the library's colour-staged confluence on sets** (`sameResolvents_confluence`): under
  both hypotheses for each order of the stages, executing `A` and then `B`, executing `B` and then
  `A`, and executing `A ∪ B` at once give the same resolvents.
* **F29, the library's pre-execution with a second programme** (`sameResolvents_preExecution`):
  for a second programme `Φ'` with no literal of a symbol of `A` (`Private Φ' A`), under semantic
  separation and normalisation for `A`, executing `A ∪ B` over `Φ'` next to the resolvents of the
  execution of `Φ` on `A` gives the same resolvents as executing `A ∪ B` over `Φ'` next to `Φ`.
  Here (Sep) holds by privacy (`separated_of_private`), and the two hypotheses give (L1\*) and (L2)
  on `A ∪ B`. With the second stage on `B` alone, the same holds
  (`sameResolvents_preExecution_second`), since in the staged programme no literal with a symbol
  of `A` has a partner (`noPartnersOn_staged`).

The converse of the first item fails: `Examples/Staging/OnlyRenames.lean` gives a programme where (Lc)
holds and semantic separation does not.

Sources. The old library's `rayInjectiveExecutionEntries_confluence` (`PartialExecutionSets.lean`,
item F28) under `RawConstellation.RenamesSelected` and `RawConstellation.Normalising`
(`PartialExecutionFragment.lean`), and `rayInjectiveExecutionEntries_expansion_disjointUnion`
and `rayInjectiveExecutionEntries_stages_disjointUnion` (`PartialExecutionUnion.lean`, item F29)
under `RawConstellation.NoSelectedRay` as well. The old library executes the stage it calls `B`
first, and here `A` is executed first; its `RenamesSelected A B` is `OnlyRenames Φ B A` here, and
its `Normalising B` is `EveryClauseInClass Φ B`. Its union `Ex_B(Φ) ⊎ Φ′` is the staged programme
`staged Φ' Φ rep`, with `Φ'` first. The old statements compare sets of entries, which are
resolvents compared up to renaming and reindexing: `SameResolvents` here. The old library assumes
`A` and `B` disjoint and closed under `op`, and the constellations objective; none of this is
used here. Its semantic separation renames by permutations of variables at every presentation of
every class; here an injective map, at each accepted interaction, suffices. The implication to
(Lc) and the converse counterexample are the paper's Remark 4.19 (`rem:library-confluence`);
F29 is discussed in Section 4.9 (`sec:library-relation`) and Proposition A.4
(`prop:redundancy`), which derives it through hiding instead.
-/

namespace TranscendentalSyntax

universe u u' v

namespace Staging

open Interaction

variable {ι : Type u} {ι' : Type u'} {Symbol : Type v}

/-! ### Renaming keeps complementarity -/

section Renaming

private theorem literal_subst_var (b : Literal Symbol) : b.subst Term.var = b := by
  cases b
  simp [Literal.subst, Term.subst_id]

/-- A literal renamed by an injective map of variables has the literal as an instance. -/
theorem exists_subst_rename {f : Nat → Nat} (hf : Function.Injective f) (a : Literal Symbol) :
    ∃ σ : Nat → Term Symbol, (a.rename f).subst σ = a := by
  classical
  let σ : Nat → Term Symbol := fun z =>
    if h : ∃ x, f x = z then .var (Classical.choose h) else .var z
  have hσ : (fun x => σ (f x)) = Term.var := funext fun x => by
    have h : ∃ y, f y = f x := ⟨x, rfl⟩
    show (if h : ∃ y, f y = f x then Term.var (Classical.choose h) else Term.var (f x)) =
      Term.var x
    split
    · next h' => rw [hf (Classical.choose_spec h')]
    · next h' => exact absurd h h'
  refine ⟨σ, ?_⟩
  obtain ⟨s, g, t⟩ := a
  show Literal.mk s g ((t.rename f).subst σ) = Literal.mk s g t
  rw [Term.subst_rename, hσ, Term.subst_id]

/-- Complementarity ascends to literals that have complementary instances (Fact 2.3). -/
theorem complementary_of_instances {a a' b b' : Literal Symbol} {σ τ : Nat → Term Symbol}
    (ha : a'.subst σ = a) (hb : b'.subst τ = b) (h : a.Complementary b) : a'.Complementary b' :=
  Literal.Complementary.of_subst (by rw [ha, hb]; exact h)

/-- A literal with an instance complementary to a literal of a clause is complementary to a
literal of each variant of the clause, in the family where that variant stands. -/
theorem hasPartner_of_variant {K : Type u'} {F : K → Clause Symbol} {k : K} {c : Clause Symbol}
    (hv : Clause.Variant (F k) c) {q : Nat} {b : Literal Symbol} (hb : c[q]? = some (.literal b))
    {a a' : Literal Symbol} {σ : Nat → Term Symbol} (ha : a'.subst σ = a)
    (hab : a.Complementary b) : HasPartner F a' := by
  obtain ⟨ρ, hρ⟩ := hv.1
  have hmem : Item.literal b ∈ (F k).subst ρ := hρ.mem_iff.2 (List.mem_of_getElem? hb)
  obtain ⟨x, hx, hxb⟩ := List.mem_map.1 hmem
  obtain ⟨b', rfl, rfl⟩ := Item.subst_eq_literal hxb
  obtain ⟨q', hq'⟩ := List.mem_iff_getElem?.1 hx
  exact ⟨k, q', b', hq', complementary_of_instances ha rfl hab⟩

end Renaming

/-! ### The library's hypotheses -/

section Hypotheses

/-- **Normalisation**, the old library's `Normalising`: every clause of `Φ` is the clause of an
instance of some interaction accepted on `A` under structural maximality. -/
def EveryClauseInClass (Φ : ι → Clause Symbol) (A : Symbol → Prop) : Prop :=
  ∀ i, ∃ δ : Interaction ι, δ.Accepted Φ A .maximal ∧ i ∈ δ.instances

/-- Under normalisation, every clause is the clause of an instance of a representative. -/
theorem EveryClauseInClass.exists_rep {Φ : ι → Clause Symbol} {A : Symbol → Prop}
    (h : EveryClauseInClass Φ A) (i : ι) :
    ∃ κ, i ∈ (Execution.rep Φ A .maximal κ).instances := by
  obtain ⟨δ, hδ, hi⟩ := h i
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hi
  obtain ⟨e⟩ := Execution.isomorphic_rep Φ A .maximal δ hδ
  have hlab := e.label n (List.getElem?_eq_some_iff.1 hn).1
  exact ⟨Execution.mk Φ A .maximal δ hδ, List.mem_of_getElem? (hlab.trans hn)⟩

variable [DecidableEq Symbol]

/-- **Semantic separation**, the old library's `RenamesSelected` with the stages named the other
way round: executing `A` only renames the unlinked literals with a symbol of `B`. In every
interaction accepted on `A` under structural maximality, let the `p`-th unlinked occurrence hold
a literal `r` with a symbol of `B` and none of `A`. Then the `p`-th item of the resolvent is `r`
renamed by an injective map of variables. -/
def OnlyRenames (Φ : ι → Clause Symbol) (A B : Symbol → Prop) : Prop :=
  ∀ δ : Interaction ι, δ.Accepted Φ A .maximal → ∀ (p : Nat) u r,
    (δ.unlinked Φ)[p]? = some u → δ.literal Φ u = some r → B r.symbol → ¬ A r.symbol →
      ∃ f : Nat → Nat, Function.Injective f ∧ (δ.resolvent Φ)[p]? = some (.literal (r.rename f))

variable {Φ : ι → Clause Symbol} {A B : Symbol → Prop}

/-- **A renamed copy in a resolvent.** Under semantic separation and normalisation, a literal of
`Φ` with a symbol of `B` and none of `A` appears, renamed by an injective map, in the resolvent of
some class of the execution on `A`. -/
theorem exists_rename_mem_resolvent (hren : OnlyRenames Φ A B) (hnorm : EveryClauseInClass Φ A)
    {i : ι} {q : Nat} {s : Literal Symbol} (hs : (Φ i)[q]? = some (.literal s))
    (hA : ¬ A s.symbol) (hB : B s.symbol) :
    ∃ (κ : Execution Φ A .maximal) (p : Nat) (f : Nat → Nat), Function.Injective f ∧
      (Execution.resolvent Φ A .maximal κ)[p]? = some (.literal (s.rename f)) := by
  obtain ⟨κ, hκ⟩ := hnorm.exists_rep i
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hκ
  have hacc := Execution.rep_accepted Φ A .maximal κ
  have hlit : (Execution.rep Φ A .maximal κ).literal Φ ⟨n, q⟩ = some s :=
    literal_eq_some.2 (item_eq_some.2 ⟨i, hn, hs⟩)
  have hun : (⟨n, q⟩ : Occurrence) ∈ (Execution.rep Φ A .maximal κ).unlinked Φ :=
    mem_unlinked.2 ⟨mem_occurrences_of_item_eq_some (literal_eq_some.1 hlit),
      fun ho => by
        obtain ⟨a, ha, hAa, -⟩ := hacc.admissible.hasPartner_of_mem_endpoints ho
        rw [hlit, Option.some.injEq] at ha
        subst ha
        exact hA hAa⟩
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hun
  obtain ⟨f, hf, hres⟩ := hren _ hacc p _ s hp hlit hB hA
  exact ⟨κ, p, f, hf, hres⟩

/-- Under semantic separation and normalisation, let `a` be complementary to a literal of `Φ`,
with a symbol of `B` and none of `A`. Then every literal with `a` as an instance is complementary
to a literal of a resolvent of the execution on `A`. -/
theorem hasPartner_resolvent_of_instance (hren : OnlyRenames Φ A B)
    (hnorm : EveryClauseInClass Φ A) {a a' : Literal Symbol} {σ : Nat → Term Symbol}
    (ha : a'.subst σ = a) (hA : ¬ A a.symbol) (hB : B a.symbol) (h : HasPartner Φ a) :
    HasPartner (Execution.resolvent Φ A .maximal) a' := by
  obtain ⟨i, q, s, hs, has⟩ := h
  have hsym : a.symbol = s.symbol := has.2.1
  obtain ⟨κ, p, f, hf, hres⟩ :=
    exists_rename_mem_resolvent hren hnorm hs (hsym ▸ hA) (hsym ▸ hB)
  obtain ⟨τ, hτ⟩ := exists_subst_rename hf s
  exact ⟨κ, p, _, hres, complementary_of_instances ha hτ has⟩

/-- **Semantic separation and normalisation imply (Lc)** (Remark 4.19). -/
theorem keepsPartnersInResolvents_of_onlyRenames (hren : OnlyRenames Φ A B)
    (hnorm : EveryClauseInClass Φ A) :
    KeepsPartnersInResolvents Φ (Execution.rep Φ A .maximal) B := by
  intro κ p u r a hu hr ha hB hpart
  have hacc := Execution.rep_accepted Φ A .maximal κ
  by_cases hA : A r.symbol
  · exact (not_hasPartner_of_mem_unlinked hacc.complete (List.mem_of_getElem? hu) hr hA
      hpart).elim
  · obtain ⟨f, hf, hres⟩ := hren _ hacc p u r hu hr hB hA
    rw [hres] at ha
    obtain rfl := Item.literal.inj (Option.some.inj ha)
    obtain ⟨σ, hσ⟩ := exists_subst_rename hf r
    exact hasPartner_resolvent_of_instance hren hnorm hσ hA hB hpart

end Hypotheses

/-! ### F28: confluence -/

section Confluence

variable [DecidableEq Symbol] {Φ : ι → Clause Symbol} {A B : Symbol → Prop}

/-- **The library's colour-staged confluence, on sets** (item F28). Under semantic separation and
normalisation for each order of the stages, executing `A` and then `B`, and executing `B` and then
`A`, give the same resolvents as executing `A ∪ B` at once. -/
theorem sameResolvents_confluence (hAB : OnlyRenames Φ A B) (hA : EveryClauseInClass Φ A)
    (hBA : OnlyRenames Φ B A) (hB : EveryClauseInClass Φ B) :
    Execution.SameResolvents (Execution.resolvent Φ A .maximal) B .maximal
        Φ (fun x => A x ∨ B x) .maximal ∧
      Execution.SameResolvents (Execution.resolvent Φ B .maximal) A .maximal
        Φ (fun x => A x ∨ B x) .maximal := by
  refine ⟨sameResolvents_twoStages (keepsPartnersInResolvents_of_onlyRenames hAB hA), ?_⟩
  have hswap : (fun x => B x ∨ A x) = (fun x => A x ∨ B x) := funext fun _ => propext or_comm
  rw [← hswap]
  exact sameResolvents_twoStages (keepsPartnersInResolvents_of_onlyRenames hBA hB)

/-- **Item F28, the two orders.** Under the same hypotheses, executing `A` and then `B` gives the
same resolvents as executing `B` and then `A`. -/
theorem sameResolvents_stages_comm (hAB : OnlyRenames Φ A B) (hA : EveryClauseInClass Φ A)
    (hBA : OnlyRenames Φ B A) (hB : EveryClauseInClass Φ B) :
    Execution.SameResolvents (Execution.resolvent Φ A .maximal) B .maximal
      (Execution.resolvent Φ B .maximal) A .maximal :=
  let h := sameResolvents_confluence hAB hA hBA hB
  h.1.trans h.2.symm

end Confluence

/-! ### F29: pre-execution with a second programme -/

section PreExecution

variable [DecidableEq Symbol] {Φ' : ι' → Clause Symbol} {Φ : ι → Clause Symbol}
  {A B : Symbol → Prop}

omit [DecidableEq Symbol] in
/-- With no literal of `Φ'` on a symbol of `A`, (Sep) holds on `A`. -/
theorem separated_of_private (h : Private Φ' A) : Separated Φ' Φ A := by
  rintro i p a - hA - ⟨j, q, b, hb, hab⟩
  exact h j q b hb (hab.2.1 ▸ hA)

/-- Under privacy, semantic separation and normalisation for `A`, (L1\*) holds on `A ∪ B`. -/
theorem keepsDirectPartners_of_onlyRenames (hpriv : Private Φ' A) (hren : OnlyRenames Φ A B)
    (hnorm : EveryClauseInClass Φ A) :
    KeepsDirectPartners Φ' Φ (Execution.rep Φ A .maximal) (fun x => A x ∨ B x) := by
  intro κ p u r a hu hr ha hAB hpart
  have hacc := Execution.rep_accepted Φ A .maximal κ
  have hA : ¬ A r.symbol := fun hA => by
    rcases hasPartner_sumElim.1 hpart with ⟨j, q, b, hb, hrb⟩ | h
    · exact hpriv j q b hb (hrb.2.1 ▸ hA)
    · exact not_hasPartner_of_mem_unlinked hacc.complete (List.mem_of_getElem? hu) hr hA h
  have hB : B r.symbol := hAB.resolve_left hA
  obtain ⟨f, hf, hres⟩ := hren _ hacc p u r hu hr hB hA
  rw [hres] at ha
  obtain rfl := Item.literal.inj (Option.some.inj ha)
  obtain ⟨σ, hσ⟩ := exists_subst_rename hf r
  rcases hasPartner_sumElim.1 hpart with ⟨j, q, b, hb, hrb⟩ | h
  · exact hasPartner_sumElim.2
      (Or.inl ⟨j, q, b, hb, complementary_of_instances hσ (literal_subst_var b) hrb⟩)
  · exact hasPartner_sumElim.2 (Or.inr (hasPartner_resolvent_of_instance hren hnorm hσ hA hB h))

/-- Under privacy, semantic separation and normalisation for `A`, (L2) holds on `A ∪ B`. -/
theorem findsPartners_of_onlyRenames (hpriv : Private Φ' A) (hren : OnlyRenames Φ A B)
    (hnorm : EveryClauseInClass Φ A) :
    FindsPartners Φ' Φ (Execution.rep Φ A .maximal) (fun x => A x ∨ B x) := by
  rintro j q s hs hAB - hpart
  have hA : ¬ A s.symbol := hpriv j q s hs
  exact hasPartner_resolvent_of_instance hren hnorm (literal_subst_var s) hA
    (hAB.resolve_left hA) hpart

/-- **The library's pre-execution with a second programme, on sets** (item F29). Let no literal of
`Φ'` have a symbol of `A`. Under semantic separation and normalisation for `A`, executing `A ∪ B`
over `Φ'` next to the resolvents of the execution of `Φ` on `A` gives the same resolvents as
executing `A ∪ B` over `Φ'` next to `Φ`. -/
theorem sameResolvents_preExecution (hpriv : Private Φ' A) (hren : OnlyRenames Φ A B)
    (hnorm : EveryClauseInClass Φ A) :
    Execution.SameResolvents (staged Φ' Φ (Execution.rep Φ A .maximal)) (fun x => A x ∨ B x)
      .maximal (direct Φ' Φ) (fun x => A x ∨ B x) .maximal :=
  sameResolvents_of_keepsDirectPartners (fun _ h => Or.inl h) (separated_of_private hpriv)
    (keepsDirectPartners_of_onlyRenames hpriv hren hnorm)
    (findsPartners_of_onlyRenames hpriv hren hnorm)

/-- In the staged programme, no literal with a symbol of `A` is complementary to a literal of the
staged programme, when no literal of `Φ'` has a symbol of `A`: the paper's Corollary 2.18 for the
resolvents. -/
theorem noPartnersOn_staged (hpriv : Private Φ' A) :
    NoPartnersOn (staged Φ' Φ (Execution.rep Φ A .maximal)) A := by
  intro s p a ha hA hpart
  cases s with
  | inl j => exact hpriv j p a ha hA
  | inr κ =>
    rcases hasPartner_sumElim.1 hpart with ⟨j, q, b, hb, hab⟩ | h
    · exact hpriv j q b hb (hab.2.1 ▸ hA)
    · exact not_hasPartner_resolvents (rep := Execution.rep Φ A .maximal)
        (Execution.rep_accepted Φ A .maximal κ).complete ha hA h

/-- **Item F29 with the second stage on `B`.** Under the same hypotheses, executing `B` over `Φ'`
next to the resolvents of the execution of `Φ` on `A` gives the same resolvents as executing
`A ∪ B` over `Φ'` next to `Φ`. -/
theorem sameResolvents_preExecution_second (hpriv : Private Φ' A) (hren : OnlyRenames Φ A B)
    (hnorm : EveryClauseInClass Φ A) :
    Execution.SameResolvents (staged Φ' Φ (Execution.rep Φ A .maximal)) B .maximal
      (direct Φ' Φ) (fun x => A x ∨ B x) .maximal :=
  (Execution.sameCounts_of_accepted_iff fun _ =>
      (accepted_or_iff (noPartnersOn_staged hpriv)).symm).sameResolvents.trans
    (sameResolvents_preExecution hpriv hren hnorm)

end PreExecution

end Staging

end TranscendentalSyntax
