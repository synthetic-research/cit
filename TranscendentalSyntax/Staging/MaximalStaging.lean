import TranscendentalSyntax.Staging.Injectivity
import TranscendentalSyntax.Staging.Surjection
import TranscendentalSyntax.Execution.Readings

/-!
# Structural maximality when the second stage selects more symbols

This module proves the paper's Theorem 4.7 and Corollary 4.8, stated there for its star
bracketing, for a staging whose first-stage symbols `A` lie inside its second-stage symbols `C`,
under structural maximality.
The setting is that of `Staging/Staging.lean`: the first part `Ψ : ι → Clause Symbol`, the rest
`Ψ' : ι' → Clause Symbol`, and pieces `rep : K → Interaction ι`; for an execution, the pieces are
the classes of the first stage and `rep` picks their representatives. The second stage runs on
`C` over the staged programme `staged Ψ' Ψ rep`, and the direct execution runs on `C` over the
direct programme `direct Ψ' Ψ`.

**The conditions.**

* `Separated Ψ' Ψ A`, the paper's (Sep) on the first-stage symbols (`Staging/Conditions.lean`).
* `KeepsDirectPartners Ψ' Ψ rep C`, written (L1\*) below. Let `u` be the `p`-th unlinked occurrence
  of a piece, holding a literal `r` with a symbol of `C` that is complementary to a literal of the
  direct programme. Then the `p`-th item of the piece's resolvent is complementary to a literal of
  the staged programme.
* `FindsPartners Ψ' Ψ rep C`, the paper's (L2) on `C` (`Staging/Conditions.lean`).

(L1\*) differs from the paper's (L1) (`KeepsPartners`) in two ways: the literal's partner may lie in
`Ψ` as well as in `Ψ'`, and the item's partner may be a literal of a resolvent as well as of `Ψ'`.
When `C ⊆ A` and every piece is structurally maximal on `A`, the two conditions are equivalent
(`keepsDirectPartners_iff_keepsPartners`): an unlinked literal of such a piece, with a symbol of
`A`, has no complementary literal in `Ψ` (`not_hasPartner_of_mem_unlinked`), and an item of a
resolvent is an instance of it. When `A ⊊ C`, an unlinked literal of a piece with a symbol of `C`
outside `A` may have partners in `Ψ`, and (L1\*) asks that they are not all lost.

**What is proved.**

* `complete_expand_of_keepsDirectPartners`: under (L1\*) and (L2), the expansion of an interaction
  structurally maximal on `C` over the staged programme is structurally maximal on `C` over the
  direct programme. Neither `C ⊆ A` nor the structural maximality of the pieces is needed.
  `accepted_expand_of_keepsDirectPartners` adds admissibility and solvability, for pieces
  admissible on `A` and solvable.
* For executions: expansion on classes (`expandMaximalOn`), which keeps resolvents up to variants
  (`resolvent_expandMaximalOn`) and is onto under (Sep) (`expandMaximalOn_surjective`, by the
  contraction and block lemmas of `Staging/Blocks.lean` and `Staging/Contraction.lean`). So
  the staged and the direct executions have the same resolvents
  (`sameResolvents_of_keepsDirectPartners`). Under (Rig) on `C`, expansion on classes is
  one-to-one (`expandMaximalOn_injective`, by `Staging/Injectivity.lean`), and the two
  executions have the same counts (`sameCounts_of_keepsDirectPartners`).
* `Execution.sameResolvents_of_surjective`: a map of classes onto the classes of another
  execution, under which each class keeps its resolvent up to variants, gives the same
  resolvents.
* The corollary "exposed values never link", in the form needed here: an unlinked literal with a
  symbol of `A`, in an interaction structurally maximal on `A`, is complementary to no literal of
  the programme (`not_hasPartner_of_mem_unlinked`), in particular to no unlinked literal of another
  such interaction (`not_complementary_of_mem_unlinked`); and a literal with a symbol of `A` in the
  resolvent of a piece structurally maximal on `A` is complementary to no literal of the resolvent
  of any piece (`not_hasPartner_resolvents`).

Sources. The paper's conditions are its Definition 4.3 (`def:conditions`); (L1\*) is not one of
them, but the form (L1) takes when `A ⊊ C`, and the paper's (Lc) of Proposition 4.18
(`prop:colour`) is (L1\*) with no rest (`Staging/StagingBySymbols.lean`). The completeness
of the expansion is Lemma 4.5 (`lem:expansion`, item F36), item 3. The map, its resolvents, its
surjectivity and its injectivity under (Rig) are Theorem 4.7 (`thm:surjection`, item F37), and the
same resolvents and the same counts are Corollary 4.8 (`cor:surjection`, item F38), items 1 and 3.
The paper states them for its star bracketing, where `A = C` holds of every symbol;
`expandMaximal` and its companions in `Staging/Surjection.lean` and
`Staging/Injectivity.lean` are that case. The proof sketch of Proposition 4.18 applies the
same lifts with `A ⊊ C`. The last item is Corollary 2.18 (`cor:exposed`): "No two rays of `Ex(Ψ)`
are dual", proved from Fact 2.3 (`fact:F1`, item F31) and Fact 2.10 (`fact:sat`, item F32).
-/

namespace TranscendentalSyntax

universe u u' u'' w v

namespace Execution

variable {Symbol : Type v} {ι : Type u} {ι' : Type u'} [DecidableEq Symbol]
  {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion}
  {P' : ι' → Clause Symbol} {A' : Symbol → Prop} {c' : Completion}

/-- A map of classes onto the classes of another execution, under which each class has a
variant resolvent, gives the same resolvents. -/
theorem sameResolvents_of_surjective {F : Execution P A c → Execution P' A' c'}
    (hF : Function.Surjective F)
    (hv : ∀ κ, Clause.Variant (resolvent P' A' c' (F κ)) (resolvent P A c κ)) :
    SameResolvents P A c P' A' c' := by
  refine ⟨fun κ => ⟨F κ, (hv κ).symm⟩, fun κ' => ?_⟩
  obtain ⟨κ, rfl⟩ := hF κ'
  exact ⟨κ, hv κ⟩

end Execution

namespace Staging

open Interaction

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v}

/-! ### Unlinked literals of structurally maximal interactions -/

section Unlinked

variable {ι₀ : Type u''} {P : ι₀ → Clause Symbol} {A : Symbol → Prop} {δ : Interaction ι₀}

/-- An unlinked literal with a symbol of `A`, in an interaction structurally maximal on `A`, is
complementary to no literal of the programme. -/
theorem not_hasPartner_of_mem_unlinked (hc : δ.Complete P A .maximal) {u : Occurrence}
    (hu : u ∈ δ.unlinked P) {r : Literal Symbol} (hr : δ.literal P u = some r)
    (hA : A r.symbol) : ¬ HasPartner P r :=
  fun h => (mem_unlinked.1 hu).2 (hc u r hr ⟨hA, h⟩)

/-- **Corollary 2.18, on literals.** An unlinked literal with a symbol of `A`, in an interaction
structurally maximal on `A`, is complementary to no literal of any interaction over the same
programme, linked or not. -/
theorem not_complementary_of_mem_unlinked (hc : δ.Complete P A .maximal) {u : Occurrence}
    (hu : u ∈ δ.unlinked P) {r : Literal Symbol} (hr : δ.literal P u = some r)
    (hA : A r.symbol) {δ' : Interaction ι₀} {u' : Occurrence} {r' : Literal Symbol}
    (hr' : δ'.literal P u' = some r') : ¬ r.Complementary r' := by
  intro h
  obtain ⟨i, -, hi⟩ := item_eq_some.1 (literal_eq_some.1 hr')
  exact not_hasPartner_of_mem_unlinked hc hu hr hA ⟨i, u'.pos, r', hi, h⟩

variable [DecidableEq Symbol]

/-- The literal at the `p`-th unlinked occurrence gives the `p`-th item of the resolvent: its
instance under the unifier, read at the occurrence's instance. -/
theorem getElem?_resolvent_of_literal {p : Nat} {u : Occurrence} {r : Literal Symbol}
    (hu : (δ.unlinked P)[p]? = some u) (hr : δ.literal P u = some r) :
    (δ.resolvent P)[p]? =
      some (.literal (r.subst fun y => ((δ.unifier P).getD .var) (slot u.inst y))) := by
  unfold resolvent
  rw [getElem?_resolventWith, hu, Option.bind_some, itemWith_of_literal hr]

/-- A literal at the `p`-th place of a resolvent is an instance of the literal at the `p`-th
unlinked occurrence. -/
theorem exists_unlinked_of_getElem?_resolvent {p : Nat} {a : Literal Symbol}
    (h : (δ.resolvent P)[p]? = some (.literal a)) :
    ∃ u r, (δ.unlinked P)[p]? = some u ∧ δ.literal P u = some r ∧
      ∃ σ : Nat → Term Symbol, a = r.subst σ := by
  unfold resolvent at h
  rw [getElem?_resolventWith] at h
  obtain ⟨u, hu, hux⟩ := Option.bind_eq_some_iff.1 h
  unfold itemWith at hux
  obtain ⟨x, hx, hxa⟩ := Option.map_eq_some_iff.1 hux
  rw [Item.rename_subst] at hxa
  obtain ⟨r, rfl, rfl⟩ := Item.subst_eq_literal hxa
  exact ⟨u, r, hu, literal_eq_some.2 hx, _, rfl⟩

/-- When the `p`-th unlinked occurrence holds the literal `r`, a literal at the `p`-th place of
the resolvent is an instance of `r`. -/
theorem eq_subst_of_getElem?_resolvent {p : Nat} {u : Occurrence} {r a : Literal Symbol}
    (hu : (δ.unlinked P)[p]? = some u) (hr : δ.literal P u = some r)
    (ha : (δ.resolvent P)[p]? = some (.literal a)) : ∃ σ : Nat → Term Symbol, a = r.subst σ := by
  have h := getElem?_resolvent_of_literal hu hr
  rw [ha] at h
  exact ⟨_, Item.literal.inj (Option.some.inj h)⟩

end Unlinked

section Exposed

variable [DecidableEq Symbol] {Ψ : ι → Clause Symbol} {rep : K → Interaction ι}
  {A : Symbol → Prop}

/-- **Corollary 2.18** (`cor:exposed`). A literal with a symbol of `A` in the resolvent of a
piece structurally maximal on `A` is complementary to no literal of the resolvent of any piece.
In the paper's words: exposed values never link. -/
theorem not_hasPartner_resolvents {k : K} (hc : (rep k).Complete Ψ A .maximal) {p : Nat}
    {a : Literal Symbol} (ha : ((rep k).resolvent Ψ)[p]? = some (.literal a))
    (hA : A a.symbol) : ¬ HasPartner (fun k => (rep k).resolvent Ψ) a := by
  intro h
  obtain ⟨u, r, hu, hr, σ, rfl⟩ := exists_unlinked_of_getElem?_resolvent ha
  exact not_hasPartner_of_mem_unlinked hc (List.mem_of_getElem? hu) hr hA
    (hasPartner_of_subst (hasPartner_of_resolvents h))

end Exposed

/-! ### The condition (L1\*) -/

section Condition

variable (Ψ' : ι' → Clause Symbol) (Ψ : ι → Clause Symbol) [DecidableEq Symbol]

/-- **(L1\*)**. Let `u` be the `p`-th unlinked occurrence of a piece, holding a literal `r` with a
symbol of `C` that is complementary to a literal of the direct programme. Then the `p`-th item of
the piece's resolvent is a literal complementary to a literal of the staged programme. This is
not a condition of the paper. Its (L1) (Definition 4.3) reads, in its words: "if the template `r`
of a free port of `δ_κ` is dual to some ray of `Ψ'`, then `u_κ(r)` is dual to some ray of `Ψ'`";
(L1\*) reads `Ψ' ⊎ Ψ` for the first `Ψ'` and `Ψ' ⊎ Ex(Ψ)` for the second. -/
def KeepsDirectPartners (rep : K → Interaction ι) (C : Symbol → Prop) : Prop :=
  ∀ k (p : Nat) u r a, ((rep k).unlinked Ψ)[p]? = some u → (rep k).literal Ψ u = some r →
    ((rep k).resolvent Ψ)[p]? = some (.literal a) → C r.symbol →
      HasPartner (direct Ψ' Ψ) r → HasPartner (staged Ψ' Ψ rep) a

end Condition

section Equivalence

variable [DecidableEq Symbol] {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
  {rep : K → Interaction ι} {A C : Symbol → Prop}

/-- **(L1\*) is (L1) when `C ⊆ A`**, for pieces structurally maximal on `A`: their unlinked
literals with a symbol of `A` have no complementary literal in `Ψ`, and the items of their
resolvents are instances of those literals. -/
theorem keepsDirectPartners_iff_keepsPartners (hCA : ∀ x, C x → A x)
    (hrep : ∀ k, (rep k).Complete Ψ A .maximal) :
    KeepsDirectPartners Ψ' Ψ rep C ↔ KeepsPartners Ψ' Ψ rep C := by
  constructor
  · intro h k p u r a hu hr ha hC hpart
    rcases hasPartner_sumElim.1
        (h k p u r a hu hr ha hC (hasPartner_sumElim.2 (Or.inl hpart))) with h' | h'
    · exact h'
    · obtain ⟨σ, rfl⟩ := eq_subst_of_getElem?_resolvent hu hr ha
      exact (not_hasPartner_of_mem_unlinked (hrep k) (List.mem_of_getElem? hu) hr (hCA _ hC)
        (hasPartner_of_subst (hasPartner_of_resolvents h'))).elim
  · intro h k p u r a hu hr ha hC hpart
    rcases hasPartner_sumElim.1 hpart with h' | h'
    · exact hasPartner_sumElim.2 (Or.inl (h k p u r a hu hr ha hC h'))
    · exact (not_hasPartner_of_mem_unlinked (hrep k) (List.mem_of_getElem? hu) hr (hCA _ hC)
        h').elim

end Equivalence

/-! ### Expansion keeps structural maximality on `C` -/

section Expansion

variable [DecidableEq Symbol] {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
  {rep : K → Interaction ι} {C : Symbol → Prop} {ε : Interaction (ι' ⊕ K)}

/-- **Lemma 4.5, item 3, with `A ⊆ C`.** Under (L1\*) and (L2), the expansion of an interaction
structurally maximal on `C` is structurally maximal on `C`. As in the paper's proof, (L1\*)
handles the unlinked occurrences of the copies, and (L2) those of the rest. -/
theorem complete_expand_of_keepsDirectPartners
    (hL1 : KeepsDirectPartners Ψ' Ψ rep C) (hL2 : FindsPartners Ψ' Ψ rep C)
    (hε : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x)
    (hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length)
    (hc : ε.Complete (staged Ψ' Ψ rep) C .maximal) :
    (expand Ψ rep ε).Complete (direct Ψ' Ψ) C .maximal := by
  intro o' r hr ⟨hCr, hpart⟩
  refine Classical.byContradiction fun hne => ?_
  have ho' : o' ∈ (expand Ψ rep ε).unlinked (direct Ψ' Ψ) :=
    mem_unlinked.2 ⟨mem_occurrences_of_item_eq_some (literal_eq_some.1 hr), hne⟩
  obtain ⟨⟨n, p⟩, ho, rfl, σ, hσ⟩ := exists_unlinked_of_expand hε hrepv ho' hr
  have hlinked : HasPartner (staged Ψ' Ψ rep) (r.subst σ) → False := fun h =>
    (mem_unlinked.1 ho).2 (hc _ _ hσ ⟨hCr, h⟩)
  obtain ⟨s, hs, -⟩ := item_eq_some.1 (literal_eq_some.1 hσ)
  cases s with
  | inl j =>
      have hj : (Ψ' j)[p]? = some (.literal r) := by
        have := literal_eq_some.1 hr
        rwa [image_inl hs, item_expand_inl hs] at this
      have hrr : r.subst σ = r := by
        have := literal_eq_some.1 hσ
        rw [item_staged_inl hs, hj] at this
        exact (Item.literal.inj (Option.some.inj this)).symm
      rw [hrr] at hlinked
      rcases hasPartner_sumElim.1 hpart with h | h
      · exact hlinked (hasPartner_sumElim.2 (Or.inl h))
      · by_cases h' : HasPartner Ψ' r
        · exact hlinked (hasPartner_sumElim.2 (Or.inl h'))
        · exact hlinked (hasPartner_sumElim.2 (Or.inr (hL2 j p r hj hCr h' h)))
  | inr k =>
      obtain ⟨u, hu, -⟩ := exists_unlinked_of_item hs (literal_eq_some.1 hσ)
      have hlt := inst_lt_of_mem_unlinked (List.mem_of_getElem? hu)
      rw [image_inr hs hu, literal_expand_inr hs hlt] at hr
      have hres : ((rep k).resolvent Ψ)[p]? = some (.literal (r.subst σ)) := by
        have := literal_eq_some.1 hσ
        rwa [item_staged_inr hs] at this
      exact hlinked (hL1 k p u r _ hu hr hres hCr hpart)

/-- **Lemma 4.5, items 1 and 3, with `A ⊆ C`.** Under (L1\*) and (L2), expansion keeps
interactions accepted for structural maximality on `C`, when the pieces are admissible on `A` and
solvable. -/
theorem accepted_expand_of_keepsDirectPartners {A : Symbol → Prop} (hAC : ∀ x, A x → C x)
    (hL1 : KeepsDirectPartners Ψ' Ψ rep C) (hL2 : FindsPartners Ψ' Ψ rep C)
    (hrep : ∀ k, (rep k).Admissible Ψ A) (hreps : ∀ k, (rep k).Solvable Ψ)
    (hε : ε.Accepted (staged Ψ' Ψ rep) C .maximal) :
    (expand Ψ rep ε).Accepted (direct Ψ' Ψ) C .maximal := by
  have hεv : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x :=
    fun _ ho => hε.admissible.exists_item ho
  have hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length :=
    fun k _ hu => (hrep k).inst_lt_of_mem_endpoints hu
  exact ⟨admissible_expand hAC hε.admissible hrep,
    (solvable_expand_iff hεv hreps hrepv).2 hε.solvable,
    complete_expand_of_keepsDirectPartners hL1 hL2 hεv hrepv hε.complete⟩

end Expansion

/-! ### Executions -/

section Executions

variable [DecidableEq Symbol] {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
  {A C : Symbol → Prop}

/-- **Theorem 4.7 with `A ⊆ C`: the map.** Expansion on the classes of the staged execution, with
the first stage structurally maximal on `A` and the second on `C`, under (L1\*) and (L2). -/
noncomputable def expandMaximalOn (hAC : ∀ x, A x → C x)
    (hL1 : KeepsDirectPartners Ψ' Ψ (Execution.rep Ψ A .maximal) C)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) C) :
    Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) C .maximal →
      Execution (direct Ψ' Ψ) C .maximal :=
  expandClass (fun κ => (Execution.rep_accepted Ψ A .maximal κ).admissible)
    fun _ hε => accepted_expand_of_keepsDirectPartners hAC hL1 hL2
      (fun κ => (Execution.rep_accepted Ψ A .maximal κ).admissible)
      (fun κ => (Execution.rep_accepted Ψ A .maximal κ).solvable) hε

/-- **Theorem 4.7 with `A ⊆ C`: resolvents.** The resolvent of the image of a class is a variant of
the resolvent of the class. -/
theorem resolvent_expandMaximalOn (hAC : ∀ x, A x → C x)
    (hL1 : KeepsDirectPartners Ψ' Ψ (Execution.rep Ψ A .maximal) C)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) C)
    (κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) C .maximal) :
    Clause.Variant (Execution.resolvent (direct Ψ' Ψ) C .maximal (expandMaximalOn hAC hL1 hL2 κ))
      (Execution.resolvent _ C .maximal κ) :=
  resolvent_expandClass _ (fun κ => (Execution.rep_accepted Ψ A .maximal κ).solvable) _ κ

/-- **Theorem 4.7 with `A ⊆ C`: onto.** Under (Sep) on `A`, (L1\*) and (L2), every class of the
direct execution on `C` is the image of a class of the staged execution: its blocks are accepted
on `A`, so it has a contraction. -/
theorem expandMaximalOn_surjective (hAC : ∀ x, A x → C x) (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsDirectPartners Ψ' Ψ (Execution.rep Ψ A .maximal) C)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) C) :
    Function.Surjective (expandMaximalOn hAC hL1 hL2) :=
  expandClass_surjective _ (fun κ => (Execution.rep_accepted Ψ A .maximal κ).solvable) _
    fun _ hδ => Contraction.nonempty hδ.admissible.nonempty
      (exists_class_of_blocks fun _ hs =>
        ⟨admissible_blockOf hδ.admissible hs, solvable_blockOf hδ.solvable hs,
          complete_blockOf_maximal hAC hsep hδ.admissible hδ.complete hs⟩)

/-- **Corollary 4.8, item 1, with `A ⊆ C`.** Under (Sep) on `A`, (L1\*) and (L2), the staged and
the direct executions on `C` have the same resolvents. -/
theorem sameResolvents_of_keepsDirectPartners (hAC : ∀ x, A x → C x) (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsDirectPartners Ψ' Ψ (Execution.rep Ψ A .maximal) C)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) C) :
    Execution.SameResolvents (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) C .maximal
      (direct Ψ' Ψ) C .maximal :=
  Execution.sameResolvents_of_surjective (expandMaximalOn_surjective hAC hsep hL1 hL2)
    (resolvent_expandMaximalOn hAC hL1 hL2)

/-- **Theorem 4.7 with `A ⊆ C`: one-to-one under (Rig).** As in `expandMaximal_injective`,
(Sep) is not needed. -/
theorem expandMaximalOn_injective (hAC : ∀ x, A x → C x)
    (hL1 : KeepsDirectPartners Ψ' Ψ (Execution.rep Ψ A .maximal) C)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) C)
    (hrig : Rigid Ψ' Ψ (Execution.rep Ψ A .maximal) C .maximal) :
    Function.Injective (expandMaximalOn hAC hL1 hL2) :=
  expandClass_injective _ _
    (ExposedPieces.of_accepted (by intro h; cases h) (Execution.rep_accepted Ψ A .maximal)) hAC
    (fun _ _ => eq_of_isomorphic_rep) hrig

/-- **Corollary 4.8, item 3, with `A ⊆ C`.** Under (Sep) on `A`, (L1\*), (L2) and (Rig) on `C`,
the staged and the direct executions on `C` have the same counts. -/
theorem sameCounts_of_keepsDirectPartners (hAC : ∀ x, A x → C x) (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsDirectPartners Ψ' Ψ (Execution.rep Ψ A .maximal) C)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) C)
    (hrig : Rigid Ψ' Ψ (Execution.rep Ψ A .maximal) C .maximal) :
    Execution.SameCounts (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) C .maximal
      (direct Ψ' Ψ) C .maximal :=
  Execution.sameCounts_iff_exists_bijective.2 ⟨expandMaximalOn hAC hL1 hL2,
    expandMaximalOn_injective hAC hL1 hL2 hrig, expandMaximalOn_surjective hAC hsep hL1 hL2,
    fun κ => (resolvent_expandMaximalOn hAC hL1 hL2 κ).symm⟩

end Executions

end Staging

end TranscendentalSyntax
