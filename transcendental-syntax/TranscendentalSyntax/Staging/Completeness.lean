import TranscendentalSyntax.Staging.Conditions
import TranscendentalSyntax.Staging.Contraction

/-!
# Completeness of expansion and contraction

This module proves which completions expansion and contraction preserve (items F36 of the
paper's appendix on Lean declarations).

* **Contraction** preserves every completion, with no condition (`Contraction.complete`;
  Lemma 4.6, `lem:contraction`, item 2, the saturation part). Each literal of the
  contraction is an instance of the literal of the interaction at the corresponding
  occurrence. Each literal of a piece's resolvent is an instance of a literal of the first
  part. So complementarity descends from the contraction to the interaction (Fact 2.3,
  `fact:F1`, item F31).
* **Expansion** preserves closure with no condition (`complete_expand_closed`). It
  preserves structural maximality under the paper's conditions (L1) and (L2)
  (`KeepsPartners`, `FindsPartners`), when the pieces are structurally maximal on the
  first-stage symbols `A` and the second-stage symbols `C` are among them
  (`complete_expand_maximal`). This is Lemma 4.5 (`lem:expansion`), item 3. As in the
  paper's proof, (L1) handles the unlinked occurrences of the copies, and (L2) the
  unlinked occurrences of the rest.

The paper states both lemmas for its star bracketing, where `A` and `C` are all symbols and
the completion is structural maximality. Closure is the second completion here; it needs no
condition in either direction.
-/

namespace TranscendentalSyntax

universe u u' w v

namespace Staging

open FiniteUnification Interaction

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v}

/-! ### Partners -/

/-- A literal has a complementary literal in a sum of two programmes exactly when it has one
in either. -/
theorem hasPartner_sumElim {ι₀ : Type u} {P : ι' → Clause Symbol} {Q : ι₀ → Clause Symbol}
    {a : Literal Symbol} :
    HasPartner (Sum.elim P Q) a ↔ HasPartner P a ∨ HasPartner Q a := by
  constructor
  · rintro ⟨i, k, b, hb, hab⟩
    cases i with
    | inl j => exact Or.inl ⟨j, k, b, hb, hab⟩
    | inr i => exact Or.inr ⟨i, k, b, hb, hab⟩
  · rintro (⟨j, k, b, hb, hab⟩ | ⟨i, k, b, hb, hab⟩)
    · exact ⟨.inl j, k, b, hb, hab⟩
    · exact ⟨.inr i, k, b, hb, hab⟩

private theorem literal_subst_var (b : Literal Symbol) : b.subst Term.var = b := by
  cases b
  simp [Literal.subst, Term.subst_id]

/-- If an instance of a literal has a complementary literal in a programme, so does the
literal (Fact 2.3). -/
theorem hasPartner_of_subst {ι₀ : Type u} {P : ι₀ → Clause Symbol} {a : Literal Symbol}
    {σ : Nat → Term Symbol} (h : HasPartner P (a.subst σ)) : HasPartner P a := by
  obtain ⟨i, k, b, hb, hab⟩ := h
  refine ⟨i, k, b, hb, Literal.Complementary.of_subst (σ := σ) (τ := Term.var) ?_⟩
  rwa [literal_subst_var]

variable [DecidableEq Symbol]

/-- A literal of the resolvent of an interaction is an instance of a literal of the
programme. -/
theorem exists_literal_of_resolvent {ι₀ : Type u} {P : ι₀ → Clause Symbol}
    {δ : Interaction ι₀} {p : Nat} {b : Literal Symbol}
    (h : (δ.resolvent P)[p]? = some (.literal b)) :
    ∃ (i : ι₀) (q : Nat) (b' : Literal Symbol) (τ : Nat → Term Symbol),
      (P i)[q]? = some (.literal b') ∧ b = b'.subst τ := by
  unfold resolvent at h
  rw [getElem?_resolventWith] at h
  obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.1 h
  unfold itemWith at hu
  obtain ⟨x, hx, hxb⟩ := Option.map_eq_some_iff.1 hu
  rw [Item.rename_subst] at hxb
  obtain ⟨b', rfl, rfl⟩ := Item.subst_eq_literal hxb
  obtain ⟨i, -, hi⟩ := item_eq_some.1 hx
  exact ⟨i, u.pos, b', _, hi, rfl⟩

/-- A literal with a complementary literal in the resolvent of some piece has one in the
first part (Fact 2.3). -/
theorem hasPartner_of_resolvents {ι₀ : Type u} {P : ι₀ → Clause Symbol}
    {rep : K → Interaction ι₀} {a : Literal Symbol}
    (h : HasPartner (fun k => (rep k).resolvent P) a) : HasPartner P a := by
  obtain ⟨k, q, b, hb, hab⟩ := h
  obtain ⟨i, q', b', τ, hb', rfl⟩ := exists_literal_of_resolvent hb
  refine ⟨i, q', b', hb', Literal.Complementary.of_subst (σ := Term.var) (τ := τ) ?_⟩
  rwa [literal_subst_var]

/-- A literal with a complementary literal in the staged programme has one in the direct
programme. -/
theorem hasPartner_direct_of_staged {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
    {rep : K → Interaction ι} {a : Literal Symbol} {σ : Nat → Term Symbol}
    (h : HasPartner (staged Ψ' Ψ rep) (a.subst σ)) : HasPartner (direct Ψ' Ψ) a := by
  rcases hasPartner_sumElim.1 h with h | h
  · exact hasPartner_sumElim.2 (Or.inl (hasPartner_of_subst h))
  · exact hasPartner_sumElim.2 (Or.inr (hasPartner_of_subst (hasPartner_of_resolvents h)))

/-! ### Contraction -/

section Contraction

variable {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol} {A C : Symbol → Prop}
  {rep : K → Interaction ι} {δ : Interaction (ι' ⊕ ι)}

/-- **Lemma 4.6, item 2 (completeness).** The contraction of an interaction complete on `C`
is complete on `C`, for every completion. -/
theorem Contraction.complete (c : Contraction Ψ' Ψ A rep δ)
    (hδ : δ.Admissible (direct Ψ' Ψ) C) (hrep : ∀ k, (rep k).Admissible Ψ A)
    {cc : Completion} (hc : δ.Complete (direct Ψ' Ψ) C cc) :
    c.contracted.Complete (staged Ψ' Ψ rep) C cc := by
  intro o a ha hreq
  refine Classical.byContradiction fun hne => ?_
  have hun : o ∈ c.contracted.unlinked (staged Ψ' Ψ rep) :=
    mem_unlinked.2 ⟨mem_occurrences_of_item_eq_some (literal_eq_some.1 ha), hne⟩
  have him := (mem_unlinked_expand (c.exists_item_contracted hδ)
    (fun k _ hu => (hrep k).inst_lt_of_mem_endpoints hu)).2 ⟨o, hun, rfl⟩
  obtain ⟨r, σ, hr, rfl⟩ := literal_image ha
  have hlt := inst_lt_of_mem_unlinked him
  have hδun := ((c.iso hδ hrep).symm.relabel_mem_unlinked_iff (direct Ψ' Ψ) hlt).2 him
  have hlit := (c.iso hδ hrep).symm.literal_relabel (direct Ψ' Ψ) hlt
  rw [hr] at hlit
  refine (mem_unlinked.1 hδun).2 (hc _ r hlit ?_)
  cases cc with
  | all => exact hreq.elim
  | closed => exact hreq
  | maximal => exact ⟨hreq.1, hasPartner_direct_of_staged hreq.2⟩

end Contraction

/-! ### Expansion -/

section Expansion

variable {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol} {rep : K → Interaction ι}
  {C : Symbol → Prop} {ε : Interaction (ι' ⊕ K)}

/-- An unlinked occurrence of an expansion with a literal is the image of an unlinked
occurrence of the staged interaction, whose literal is an instance of it. -/
theorem exists_unlinked_of_expand
    (hε : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x)
    (hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length)
    {o' : Occurrence} (ho' : o' ∈ (expand Ψ rep ε).unlinked (direct Ψ' Ψ)) {r : Literal Symbol}
    (hr : (expand Ψ rep ε).literal (direct Ψ' Ψ) o' = some r) :
    ∃ o ∈ ε.unlinked (staged Ψ' Ψ rep), o' = image Ψ rep ε o ∧
      ∃ σ, ε.literal (staged Ψ' Ψ rep) o = some (r.subst σ) := by
  obtain ⟨o, ho, rfl⟩ := (mem_unlinked_expand hε hrepv).1 ho'
  obtain ⟨x, hx⟩ := mem_occurrences_iff.1 (mem_unlinked.1 ho).1
  obtain ⟨y, σ, hy, rfl⟩ := item_image hx
  rw [literal_eq_some.1 hr] at hy
  cases hy
  exact ⟨o, ho, rfl, σ, literal_eq_some.2 hx⟩

/-- **Expansion preserves closure**, with no condition. -/
theorem complete_expand_closed
    (hε : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x)
    (hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length)
    (hc : ε.Complete (staged Ψ' Ψ rep) C .closed) :
    (expand Ψ rep ε).Complete (direct Ψ' Ψ) C .closed := by
  intro o' r hr hreq
  refine Classical.byContradiction fun hne => ?_
  have ho' : o' ∈ (expand Ψ rep ε).unlinked (direct Ψ' Ψ) :=
    mem_unlinked.2 ⟨mem_occurrences_of_item_eq_some (literal_eq_some.1 hr), hne⟩
  obtain ⟨o, ho, -, σ, hσ⟩ := exists_unlinked_of_expand hε hrepv ho' hr
  exact (mem_unlinked.1 ho).2 (hc o _ hσ hreq)

/-- **Lemma 4.5, item 3.** Expansion preserves structural maximality under (L1) and (L2),
when the pieces are structurally maximal on `A` and every symbol of `C` is in `A`. -/
theorem complete_expand_maximal {A : Symbol → Prop} (hCA : ∀ x, C x → A x)
    (hL1 : KeepsPartners Ψ' Ψ rep C) (hL2 : FindsPartners Ψ' Ψ rep C)
    (hrepc : ∀ k, (rep k).Complete Ψ A .maximal)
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
      obtain ⟨u, hu, hux⟩ := exists_unlinked_of_item hs (literal_eq_some.1 hσ)
      have hlt := inst_lt_of_mem_unlinked (List.mem_of_getElem? hu)
      rw [image_inr hs hu, literal_expand_inr hs hlt] at hr
      have hres : ((rep k).resolvent Ψ)[p]? = some (.literal (r.subst σ)) := by
        have := literal_eq_some.1 hσ
        rwa [item_staged_inr hs] at this
      rcases hasPartner_sumElim.1 hpart with h | h
      · exact hlinked (hasPartner_sumElim.2 (Or.inl
          (hL1 k p u r _ hu hr hres hCr h)))
      · exact (mem_unlinked.1 (List.mem_of_getElem? hu)).2
          (hrepc k u r hr ⟨hCA _ hCr, h⟩)

end Expansion

end Staging

end TranscendentalSyntax
