import TranscendentalSyntax.Staging.Completeness

/-!
# Reattachments

A reattachment of an interaction `ε` over the staged programme moves the link ends at each
instance of a piece by a self-isomorphism of the piece (`reattach`, the paragraph before the
paper's Proposition 4.10, `prop:split`). This module proves the facts about reattachments
that item 2 of that proposition (item F39 of the paper's appendix on Lean declarations)
uses, with the paper's argument.

* **Positions.** A self-isomorphism `e` of a piece moves the `p`-th unlinked occurrence to its
  image (`getElem?_movePosition`), and `e.symm` moves it back (`movePosition_symm`).
* **Items.** For a solvable piece, the items of its resolvent at the moved positions are
  instances of the items at the positions, all by one substitution, and conversely
  (`resolvent_movePosition`, `exists_forward_subst`, `exists_back_subst`). This is the
  paper's remark that the principal solution of a piece is invariant under a
  self-isomorphism up to renaming: the self-isomorphism turns the principal unifier into
  another unifier of the same equations, which factors through the principal one.
* **Acceptance.** So a reattachment of an accepted interaction is accepted, for every
  completion (`accepted_reattach`). Complementarity and partners descend from instances
  (the paper's Fact 2.3, `fact:F1`, item F31), and a solution of `ε` gives one of the
  reattachment by the substitutions that take the moved items back.
* **Expansions.** A reattachment has an expansion isomorphic to that of `ε`: on the copy of
  a piece `k` at instance `n`, the isomorphism is `α n k` (`reattachIso`,
  `isomorphic_expand_reattach`).

Reattachments are stated for arbitrary pieces, as in `Staging/Staging.lean`.
-/

namespace TranscendentalSyntax

universe u u' w v

namespace Staging

open FiniteUnification Interaction

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v}

/-! ### Moving positions -/

section Positions

variable {Ψ : ι → Clause Symbol} {δ : Interaction ι}

theorem movePosition_of_getElem? (e : Iso δ δ) {p : Nat} {u : Occurrence}
    (hu : (δ.unlinked Ψ)[p]? = some u) :
    movePosition Ψ e p = (δ.unlinked Ψ).idxOf (u.relabel e.toFun) := by
  unfold movePosition
  rw [hu]

theorem movePosition_of_none (e : Iso δ δ) {p : Nat} (hu : (δ.unlinked Ψ)[p]? = none) :
    movePosition Ψ e p = p := by
  unfold movePosition
  rw [hu]

/-- A self-isomorphism moves the `p`-th unlinked occurrence to its image. -/
theorem getElem?_movePosition (e : Iso δ δ) {p : Nat} {u : Occurrence}
    (hu : (δ.unlinked Ψ)[p]? = some u) :
    (δ.unlinked Ψ)[movePosition Ψ e p]? = some (u.relabel e.toFun) := by
  have hlt := inst_lt_of_mem_unlinked (List.mem_of_getElem? hu)
  have hmem : u.relabel e.toFun ∈ δ.unlinked Ψ :=
    (e.relabel_mem_unlinked_iff Ψ hlt).2 (List.mem_of_getElem? hu)
  rw [movePosition_of_getElem? e hu]
  have hidx := List.idxOf_lt_length_of_mem hmem
  rw [List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]

/-- Moving by the inverse undoes a move. -/
theorem movePosition_symm (e : Iso δ δ) (p : Nat) :
    movePosition Ψ e.symm (movePosition Ψ e p) = p := by
  cases hu : (δ.unlinked Ψ)[p]? with
  | none => rw [movePosition_of_none e hu, movePosition_of_none e.symm hu]
  | some u =>
      have hlt := inst_lt_of_mem_unlinked (List.mem_of_getElem? hu)
      rw [movePosition_of_getElem? e.symm (getElem?_movePosition e hu), Iso.symm_toFun,
        e.relabel_relabel hlt]
      obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.1 hu
      exact unlinked_nodup.idxOf_getElem p hp

/-- Moving undoes a move by the inverse. -/
theorem movePosition_symm' (e : Iso δ δ) (p : Nat) :
    movePosition Ψ e (movePosition Ψ e.symm p) = p :=
  movePosition_symm e.symm p

/-- A move stays below the number of unlinked occurrences, or does not move. -/
theorem movePosition_lt (e : Iso δ δ) (p : Nat) :
    movePosition Ψ e p < p + 1 + (δ.unlinked Ψ).length := by
  cases hu : (δ.unlinked Ψ)[p]? with
  | none =>
      rw [movePosition_of_none e hu]
      omega
  | some u =>
      have := (List.getElem?_eq_some_iff.1 (getElem?_movePosition e hu)).1
      omega

variable [DecidableEq Symbol]

/-- **The items of a resolvent at moved positions.** For a solvable interaction, the items of
its resolvent at the positions a self-isomorphism moves to are instances of the items at the
positions, all by one substitution. The self-isomorphism renames the variables of each
instance to those of its image, which turns the principal unifier into another unifier of
the same equations; that one factors through the principal unifier. -/
theorem resolvent_movePosition (hsol : δ.Solvable Ψ) (e : Iso δ δ) :
    ∃ θ : Nat → Term Symbol, ∀ p,
      (δ.resolvent Ψ)[movePosition Ψ e p]? = (δ.resolvent Ψ)[p]?.map (Item.subst θ) := by
  obtain ⟨μ, hμ⟩ := solvable_iff_unifier.1 hsol
  have hprin := unifier_principal hμ
  obtain ⟨θ, hθ⟩ := hprin.2 _ (e.solves_rename Ψ hprin.1)
  refine ⟨θ, fun p => ?_⟩
  have hres : δ.resolvent Ψ = δ.resolventWith Ψ μ := by
    unfold resolvent
    rw [hμ]
    rfl
  rw [hres, getElem?_resolventWith, getElem?_resolventWith]
  cases hu : (δ.unlinked Ψ)[p]? with
  | none =>
      rw [movePosition_of_none e hu, hu]
      rfl
  | some u =>
      rw [getElem?_movePosition e hu]
      have hlt := inst_lt_of_mem_unlinked (List.mem_of_getElem? hu)
      simp only [Option.bind_some, itemWith, e.item_relabel Ψ hlt, Option.map_map,
        Occurrence.relabel_inst]
      congr 1
      funext x
      simp only [Function.comp_apply, Item.rename_subst, Item.subst_comp]
      apply Item.subst_congr
      intro y
      have h := hθ (slot u.inst y)
      simp only [renameSlots_slot] at h
      exact h

end Positions

/-! ### Reattached occurrences -/

section Occurrences

variable {Ψ : ι → Clause Symbol} {rep : K → Interaction ι} {ε : Interaction (ι' ⊕ K)}
  {α : Nat → ∀ k, Iso (rep k) (rep k)}

@[simp] theorem reattachOccurrence_inst (o : Occurrence) :
    (reattachOccurrence Ψ rep ε α o).inst = o.inst := by
  unfold reattachOccurrence
  split <;> rfl

theorem reattachOccurrence_inr {n p : Nat} {k : K} (hs : ε.instances[n]? = some (.inr k)) :
    reattachOccurrence Ψ rep ε α ⟨n, p⟩ = ⟨n, movePosition Ψ (α n k) p⟩ := by
  simp [reattachOccurrence, hs]

theorem reattachOccurrence_inl {n p : Nat} {j : ι'} (hs : ε.instances[n]? = some (.inl j)) :
    reattachOccurrence Ψ rep ε α ⟨n, p⟩ = ⟨n, p⟩ := by
  simp [reattachOccurrence, hs]

theorem reattachOccurrence_none {n p : Nat} (hs : ε.instances[n]? = none) :
    reattachOccurrence Ψ rep ε α ⟨n, p⟩ = ⟨n, p⟩ := by
  simp [reattachOccurrence, hs]

/-- Reattaching by the inverses undoes a reattachment. -/
theorem reattachOccurrence_symm (o : Occurrence) :
    reattachOccurrence Ψ rep ε (fun n k => (α n k).symm) (reattachOccurrence Ψ rep ε α o) = o := by
  obtain ⟨n, p⟩ := o
  cases hs : ε.instances[n]? with
  | none => rw [reattachOccurrence_none hs, reattachOccurrence_none hs]
  | some s =>
      cases s with
      | inl j => rw [reattachOccurrence_inl hs, reattachOccurrence_inl hs]
      | inr k => rw [reattachOccurrence_inr hs, reattachOccurrence_inr hs, movePosition_symm]

/-- A reattachment undoes the reattachment by the inverses. -/
theorem reattachOccurrence_symm' (o : Occurrence) :
    reattachOccurrence Ψ rep ε α (reattachOccurrence Ψ rep ε (fun n k => (α n k).symm) o) = o := by
  obtain ⟨n, p⟩ := o
  cases hs : ε.instances[n]? with
  | none => rw [reattachOccurrence_none hs, reattachOccurrence_none hs]
  | some s =>
      cases s with
      | inl j => rw [reattachOccurrence_inl hs, reattachOccurrence_inl hs]
      | inr k => rw [reattachOccurrence_inr hs, reattachOccurrence_inr hs, movePosition_symm']

theorem reattachOccurrence_injective :
    Function.Injective (reattachOccurrence Ψ rep ε α) :=
  Function.LeftInverse.injective (g := reattachOccurrence Ψ rep ε fun n k => (α n k).symm)
    reattachOccurrence_symm

/-- The linked occurrences of a reattachment are the reattached linked occurrences. -/
theorem endpoints_reattach :
    (reattach Ψ rep ε α).endpoints = ε.endpoints.map (reattachOccurrence Ψ rep ε α) := by
  simp only [endpoints, reattach, List.flatMap_map, List.map_flatMap, List.map_cons,
    List.map_nil]

theorem reattachOccurrence_lt (o : Occurrence) :
    (reattachOccurrence Ψ rep ε α o).pos <
      (match ε.instances[o.inst]? with
        | some (.inr k) => o.pos + 1 + ((rep k).unlinked Ψ).length
        | _ => o.pos + 1) := by
  obtain ⟨n, p⟩ := o
  cases hs : ε.instances[n]? with
  | none =>
      rw [reattachOccurrence_none hs]
      simp
  | some s =>
      cases s with
      | inl j =>
          rw [reattachOccurrence_inl hs]
          simp
      | inr k =>
          rw [reattachOccurrence_inr hs]
          exact movePosition_lt (α n k) p

end Occurrences

/-! ### Reattachments are accepted -/

section Acceptance

variable [DecidableEq Symbol] {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
  {rep : K → Interaction ι} {ε : Interaction (ι' ⊕ K)} {α : Nat → ∀ k, Iso (rep k) (rep k)}

/-- At each instance, the items at the reattached occurrences are instances of the items at
the occurrences, by one substitution. -/
theorem exists_forward_subst (hsol : ∀ k, (rep k).Solvable Ψ) (n : Nat) :
    ∃ θ : Nat → Term Symbol, ∀ p,
      ε.item (staged Ψ' Ψ rep) (reattachOccurrence Ψ rep ε α ⟨n, p⟩) =
        (ε.item (staged Ψ' Ψ rep) ⟨n, p⟩).map (Item.subst θ) := by
  cases hs : ε.instances[n]? with
  | none =>
      refine ⟨Term.var, fun p => ?_⟩
      rw [reattachOccurrence_none hs]
      cases ε.item (staged Ψ' Ψ rep) ⟨n, p⟩ <;> simp
  | some s =>
      cases s with
      | inl j =>
          refine ⟨Term.var, fun p => ?_⟩
          rw [reattachOccurrence_inl hs]
          cases ε.item (staged Ψ' Ψ rep) ⟨n, p⟩ <;> simp
      | inr k =>
          obtain ⟨θ, hθ⟩ := resolvent_movePosition (Ψ := Ψ) (hsol k) (α n k)
          refine ⟨θ, fun p => ?_⟩
          rw [reattachOccurrence_inr hs, item_staged_inr hs, item_staged_inr hs]
          exact hθ p

/-- At each instance, the items at the occurrences are instances of the items at the
reattached occurrences, by one substitution. -/
theorem exists_back_subst (hsol : ∀ k, (rep k).Solvable Ψ) (n : Nat) :
    ∃ θ : Nat → Term Symbol, ∀ p,
      ε.item (staged Ψ' Ψ rep) ⟨n, p⟩ =
        (ε.item (staged Ψ' Ψ rep) (reattachOccurrence Ψ rep ε α ⟨n, p⟩)).map (Item.subst θ) := by
  cases hs : ε.instances[n]? with
  | none =>
      refine ⟨Term.var, fun p => ?_⟩
      rw [reattachOccurrence_none hs]
      cases ε.item (staged Ψ' Ψ rep) ⟨n, p⟩ <;> simp
  | some s =>
      cases s with
      | inl j =>
          refine ⟨Term.var, fun p => ?_⟩
          rw [reattachOccurrence_inl hs]
          cases ε.item (staged Ψ' Ψ rep) ⟨n, p⟩ <;> simp
      | inr k =>
          obtain ⟨θ, hθ⟩ := resolvent_movePosition (Ψ := Ψ) (hsol k) (α n k).symm
          refine ⟨θ, fun p => ?_⟩
          rw [reattachOccurrence_inr hs, item_staged_inr hs, item_staged_inr hs]
          have h := hθ (movePosition Ψ (α n k) p)
          rwa [movePosition_symm] at h

omit [DecidableEq Symbol] in
/-- A literal whose instance is at an occurrence. -/
private theorem literal_of_map_subst {x : Option (Item Symbol)} {θ : Nat → Term Symbol}
    {a : Literal Symbol} (h : x.map (Item.subst θ) = some (.literal a)) :
    ∃ a', x = some (.literal a') ∧ a = a'.subst θ := by
  obtain ⟨y, rfl, hy⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨a', rfl, rfl⟩ := Item.subst_eq_literal hy
  exact ⟨a', rfl, rfl⟩

theorem admissible_reattach (hsol : ∀ k, (rep k).Solvable Ψ) {C : Symbol → Prop}
    (hε : ε.Admissible (staged Ψ' Ψ rep) C) (α : Nat → ∀ k, Iso (rep k) (rep k)) :
    (reattach Ψ rep ε α).Admissible (staged Ψ' Ψ rep) C where
  nonempty := hε.nonempty
  complementary l hl := by
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
    obtain ⟨a, b, ha, hb, hA, hab⟩ := hε.complementary l₀ hl₀
    obtain ⟨θ₁, h₁⟩ := exists_back_subst (Ψ' := Ψ') (ε := ε) (α := α) hsol l₀.1.inst
    obtain ⟨θ₂, h₂⟩ := exists_back_subst (Ψ' := Ψ') (ε := ε) (α := α) hsol l₀.2.inst
    have e₁ := h₁ l₀.1.pos
    have e₂ := h₂ l₀.2.pos
    rw [literal_eq_some.1 ha] at e₁
    rw [literal_eq_some.1 hb] at e₂
    obtain ⟨a', ha', rfl⟩ := literal_of_map_subst e₁.symm
    obtain ⟨b', hb', rfl⟩ := literal_of_map_subst e₂.symm
    exact ⟨a', b', literal_eq_some.2 ha', literal_eq_some.2 hb', hA,
      Literal.Complementary.of_subst hab⟩
  disjoint := by
    rw [endpoints_reattach]
    exact nodup_map_of_injOn hε.disjoint fun _ _ _ _ h => reattachOccurrence_injective h
  connected n hn := by
    refine Reaches.map id (fun {a b} hab => ?_) (hε.connected n hn)
    obtain ⟨l, hl, h⟩ := hab
    exact ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, by simpa using h⟩

theorem solvable_reattach (hsol : ∀ k, (rep k).Solvable Ψ)
    (hε : ε.Solvable (staged Ψ' Ψ rep)) (α : Nat → ∀ k, Iso (rep k) (rep k)) :
    (reattach Ψ rep ε α).Solvable (staged Ψ' Ψ rep) := by
  obtain ⟨ρ, hρ⟩ := hε
  obtain ⟨θ, hθ⟩ := Classical.axiomOfChoice
    (fun n => exists_back_subst (Ψ' := Ψ') (ε := ε) (α := α) hsol n)
  let ρ' : Nat → Term Symbol := fun v =>
    match unslot v with
    | some (n, y) => ((θ n y).rename (slot n)).subst ρ
    | none => .var v
  have hkey : ∀ (n : Nat) (t : Term Symbol),
      (t.rename (slot n)).subst ρ' = ((t.subst (θ n)).rename (slot n)).subst ρ := by
    intro n t
    rw [Term.subst_rename, Term.subst_rename, Term.subst_comp]
    congr 1
    funext x
    simp only [ρ', unslot_slot]
    rw [Term.subst_rename]
  refine ⟨ρ', fun q hq => ?_⟩
  obtain ⟨l, hl, h₁, h₂⟩ := mem_equations.mp hq
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
  have hargs : ∀ o : Occurrence, ∀ t,
      (reattach Ψ rep ε α).argument (staged Ψ' Ψ rep) (reattachOccurrence Ψ rep ε α o) = some t →
      ∃ s, ε.argument (staged Ψ' Ψ rep) o = some s ∧ t.subst ρ' = s.subst ρ := by
    intro o t ht
    obtain ⟨n, p⟩ := o
    simp only [argument, Option.map_eq_some_iff, reattachOccurrence_inst] at ht
    obtain ⟨a', ha', rfl⟩ := ht
    have ha'' : ε.item (staged Ψ' Ψ rep) (reattachOccurrence Ψ rep ε α ⟨n, p⟩) =
        some (.literal a') := literal_eq_some.1 ha'
    have hl : ε.literal (staged Ψ' Ψ rep) ⟨n, p⟩ = some (a'.subst (θ n)) :=
      literal_eq_some.2 (by rw [hθ n p, ha'']; rfl)
    refine ⟨(a'.subst (θ n)).arg.rename (slot n), ?_, hkey n a'.arg⟩
    simp only [argument, hl, Option.map_some]
  obtain ⟨s₁, hs₁, e₁⟩ := hargs l₀.1 q.1 h₁
  obtain ⟨s₂, hs₂, e₂⟩ := hargs l₀.2 q.2 h₂
  rw [e₁, e₂]
  exact hρ _ (mem_equations_of_mem_links hl₀ hs₁ hs₂)

omit [DecidableEq Symbol] in
/-- A completion requires a literal when it requires an instance of it. -/
theorem requires_of_subst {ι₀ : Type u} {P : ι₀ → Clause Symbol} {A : Symbol → Prop}
    {c : Completion} {a : Literal Symbol} {θ : Nat → Term Symbol}
    (h : c.Requires P A (a.subst θ)) : c.Requires P A a := by
  cases c with
  | all => exact h.elim
  | closed => exact h
  | maximal => exact ⟨h.1, hasPartner_of_subst h.2⟩

theorem complete_reattach (hsol : ∀ k, (rep k).Solvable Ψ) {C : Symbol → Prop}
    {c : Completion} (hε : ε.Complete (staged Ψ' Ψ rep) C c)
    (α : Nat → ∀ k, Iso (rep k) (rep k)) :
    (reattach Ψ rep ε α).Complete (staged Ψ' Ψ rep) C c := by
  intro o' a' ha' hreq
  have hro := reattachOccurrence_symm' (Ψ := Ψ) (rep := rep) (ε := ε) (α := α) o'
  generalize reattachOccurrence Ψ rep ε (fun n k => (α n k).symm) o' = o at hro
  obtain ⟨n, p⟩ := o
  subst hro
  obtain ⟨θ, hθ⟩ := exists_forward_subst (Ψ' := Ψ') (ε := ε) (α := α) hsol n
  have e := hθ p
  have ha'' : ε.item (staged Ψ' Ψ rep) (reattachOccurrence Ψ rep ε α ⟨n, p⟩) =
      some (.literal a') := literal_eq_some.1 ha'
  rw [ha''] at e
  obtain ⟨a, ha, rfl⟩ := literal_of_map_subst e.symm
  have hmem := hε _ a (literal_eq_some.2 ha) (requires_of_subst hreq)
  rw [endpoints_reattach]
  exact List.mem_map_of_mem hmem

/-- **Reattachments of accepted interactions are accepted**, for every completion, when the
pieces are solvable. -/
theorem accepted_reattach (hsol : ∀ k, (rep k).Solvable Ψ) {C : Symbol → Prop}
    {c : Completion} (hε : ε.Accepted (staged Ψ' Ψ rep) C c)
    (α : Nat → ∀ k, Iso (rep k) (rep k)) :
    (reattach Ψ rep ε α).Accepted (staged Ψ' Ψ rep) C c :=
  ⟨admissible_reattach hsol hε.admissible α, solvable_reattach hsol hε.solvable α,
    complete_reattach hsol hε.complete α⟩

end Acceptance

/-! ### Expansions of reattachments -/

section Expansions

variable {Ψ : ι → Clause Symbol} {rep : K → Interaction ι}

/-- The map on the instances of an expansion that applies `f n k` within the copy of a piece
`k` at instance `n`, and fixes the other instances. -/
def copyRelabel (rep : K → Interaction ι) (ε : Interaction (ι' ⊕ K))
    (f : Nat → K → Nat → Nat) (N : Nat) : Nat :=
  match ε.instances[(locate (widths rep ε) N).1]? with
  | some (.inr k) =>
      offset rep ε (locate (widths rep ε) N).1 +
        f (locate (widths rep ε) N).1 k (locate (widths rep ε) N).2
  | _ => N

variable {ε : Interaction (ι' ⊕ K)} {f g : Nat → K → Nat → Nat}

theorem copyRelabel_inr {n m : Nat} {k : K} (hs : ε.instances[n]? = some (.inr k))
    (hm : m < (rep k).instances.length) :
    copyRelabel rep ε f (offset rep ε n + m) = offset rep ε n + f n k m := by
  unfold copyRelabel
  rw [locate_offset rep hs (by simpa using hm)]
  simp [hs]

theorem copyRelabel_inl {n : Nat} {j : ι'} (hs : ε.instances[n]? = some (.inl j)) :
    copyRelabel rep ε f (offset rep ε n) = offset rep ε n := by
  have h := locate_offset rep hs (m := 0) (by simp)
  rw [Nat.add_zero] at h
  unfold copyRelabel
  rw [h]
  simp [hs]

theorem copyRelabel_lt
    (hf : ∀ n k, ε.instances[n]? = some (.inr k) →
      ∀ m < (rep k).instances.length, f n k m < (rep k).instances.length)
    {N : Nat} (hN : N < (expand Ψ rep ε).instances.length) :
    copyRelabel rep ε f N < (expand Ψ rep ε).instances.length := by
  obtain ⟨n, s, hs, m, hm, rfl⟩ := exists_block hN
  cases s with
  | inl j =>
      have h0 : m = 0 := by simpa using hm
      subst h0
      rw [Nat.add_zero, copyRelabel_inl hs]
      simpa using hN
  | inr k =>
      have hm' : m < (rep k).instances.length := by simpa using hm
      rw [copyRelabel_inr hs hm']
      exact offset_add_lt_length hs (by simpa using hf n k hs m hm')

theorem copyRelabel_left
    (hfg : ∀ n k, ε.instances[n]? = some (.inr k) →
      ∀ m < (rep k).instances.length, f n k m < (rep k).instances.length ∧ g n k (f n k m) = m)
    {N : Nat} (hN : N < (expand Ψ rep ε).instances.length) :
    copyRelabel rep ε g (copyRelabel rep ε f N) = N := by
  obtain ⟨n, s, hs, m, hm, rfl⟩ := exists_block hN
  cases s with
  | inl j =>
      have h0 : m = 0 := by simpa using hm
      subst h0
      rw [Nat.add_zero, copyRelabel_inl hs, copyRelabel_inl hs]
  | inr k =>
      have hm' : m < (rep k).instances.length := by simpa using hm
      obtain ⟨hlt, hinv⟩ := hfg n k hs m hm'
      rw [copyRelabel_inr hs hm', copyRelabel_inr hs hlt, hinv]

theorem copyRelabel_label
    (hf : ∀ n k, ε.instances[n]? = some (.inr k) →
      ∀ m < (rep k).instances.length, f n k m < (rep k).instances.length ∧
        (rep k).instances[f n k m]? = (rep k).instances[m]?)
    {N : Nat} (hN : N < (expand Ψ rep ε).instances.length) :
    (expand Ψ rep ε).instances[copyRelabel rep ε f N]? = (expand Ψ rep ε).instances[N]? := by
  obtain ⟨n, s, hs, m, hm, rfl⟩ := exists_block hN
  cases s with
  | inl j =>
      have h0 : m = 0 := by simpa using hm
      subst h0
      rw [Nat.add_zero, copyRelabel_inl hs]
  | inr k =>
      have hm' : m < (rep k).instances.length := by simpa using hm
      obtain ⟨hlt, hlab⟩ := hf n k hs m hm'
      rw [copyRelabel_inr hs hm', getElem?_expand_inr hs hlt, getElem?_expand_inr hs hm', hlab]

/-- The map carries the links of the copies to links of the copies, when each `f n k` carries
the links of the piece to links. -/
theorem copyLinks_relabel {A : Symbol → Prop} (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hf : ∀ n k, ε.instances[n]? = some (.inr k) → ∀ l ∈ (rep k).links,
      (rep k).Linked (l.1.relabel (f n k)) (l.2.relabel (f n k)))
    {L : Link} (hL : L ∈ copyLinks rep ε) :
    (L.1.relabel (copyRelabel rep ε f), L.2.relabel (copyRelabel rep ε f)) ∈ copyLinks rep ε ∨
      (L.2.relabel (copyRelabel rep ε f), L.1.relabel (copyRelabel rep ε f)) ∈
        copyLinks rep ε := by
  obtain ⟨n, k, hk, l, hl, rfl⟩ := mem_copyLinks.1 hL
  have h1 := (hrep k).inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩)
  have h2 := (hrep k).inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩)
  have e1 : (shiftLink (offset rep ε n) l).1.relabel (copyRelabel rep ε f) =
      (l.1.relabel (f n k)).relabel (offset rep ε n + ·) := by
    simp only [shiftLink, Occurrence.relabel, copyRelabel_inr hk h1]
  have e2 : (shiftLink (offset rep ε n) l).2.relabel (copyRelabel rep ε f) =
      (l.2.relabel (f n k)).relabel (offset rep ε n + ·) := by
    simp only [shiftLink, Occurrence.relabel, copyRelabel_inr hk h2]
  rw [e1, e2]
  rcases hf n k hk l hl with h | h
  · exact Or.inl (mem_copyLinks.2 ⟨n, k, hk, _, h, rfl⟩)
  · exact Or.inr (mem_copyLinks.2 ⟨n, k, hk, _, h, rfl⟩)

variable [DecidableEq Symbol] {Ψ' : ι' → Clause Symbol} {α : Nat → ∀ k, Iso (rep k) (rep k)}

/-- The image of an occurrence in the expansion of `ε`, moved by the self-isomorphisms on the
copies, is the image of the reattached occurrence in the expansion of the reattachment. -/
theorem relabel_image_reattach {o : Occurrence} {x : Item Symbol}
    (hx : ε.item (staged Ψ' Ψ rep) o = some x) :
    (image Ψ rep ε o).relabel (copyRelabel rep ε fun n k => (α n k).toFun) =
      image Ψ rep (reattach Ψ rep ε α) (reattachOccurrence Ψ rep ε α o) := by
  obtain ⟨n, p⟩ := o
  obtain ⟨s, hs, -⟩ := item_eq_some.1 hx
  have hs' : (reattach Ψ rep ε α).instances[n]? = some s := hs
  cases s with
  | inl j =>
      rw [reattachOccurrence_inl hs, image_inl hs p, image_inl hs' p]
      simp only [Occurrence.relabel, copyRelabel_inl hs]
      rfl
  | inr k =>
      obtain ⟨u, hu, -⟩ := exists_unlinked_of_item hs hx
      have hlt := inst_lt_of_mem_unlinked (List.mem_of_getElem? hu)
      rw [reattachOccurrence_inr hs, image_inr hs hu,
        image_inr hs' (getElem?_movePosition (α n k) hu)]
      simp only [Occurrence.relabel, copyRelabel_inr hs hlt]
      rfl

theorem image_inst_lt {o : Occurrence} {x : Item Symbol}
    (hx : ε.item (staged Ψ' Ψ rep) o = some x) :
    (image Ψ rep ε o).inst < (expand Ψ rep ε).instances.length := by
  obtain ⟨s, hs, m, hm, he⟩ := image_mem_block hx
  rw [he]
  exact offset_add_lt_length hs hm

/-- **The expansion of a reattachment**: the isomorphism that is `α n k` on the copy of a piece
`k` at instance `n`. -/
def reattachIso {A C : Symbol → Prop} (hε : ε.Admissible (staged Ψ' Ψ rep) C)
    (hrep : ∀ k, (rep k).Admissible Ψ A) (α : Nat → ∀ k, Iso (rep k) (rep k)) :
    Iso (expand Ψ rep ε) (expand Ψ rep (reattach Ψ rep ε α)) where
  toFun := copyRelabel rep ε fun n k => (α n k).toFun
  invFun := copyRelabel rep ε fun n k => (α n k).invFun
  toFun_lt _ hN := copyRelabel_lt (fun n k _ m hm => (α n k).toFun_lt m hm) hN
  invFun_lt _ hN := copyRelabel_lt (Ψ := Ψ) (fun n k _ m hm => (α n k).invFun_lt m hm) hN
  left_inv _ hN :=
    copyRelabel_left (fun n k _ m hm => ⟨(α n k).toFun_lt m hm, (α n k).left_inv m hm⟩) hN
  right_inv _ hN :=
    copyRelabel_left (Ψ := Ψ) (fun n k _ m hm => ⟨(α n k).invFun_lt m hm, (α n k).right_inv m hm⟩) hN
  label _ hN :=
    copyRelabel_label (fun n k _ m hm => ⟨(α n k).toFun_lt m hm, (α n k).label m hm⟩) hN
  links_fwd L hL := by
    rcases List.mem_append.1 hL with h | h
    · rcases copyLinks_relabel hrep (fun n k _ l hl => (α n k).links_fwd l hl) h with h' | h'
      · exact Or.inl (List.mem_append_left _ h')
      · exact Or.inr (List.mem_append_left _ h')
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
      obtain ⟨x₁, hx₁⟩ := hε.exists_item (mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩)
      obtain ⟨x₂, hx₂⟩ := hε.exists_item (mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩)
      refine Or.inl (List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, ?_⟩))
      dsimp only
      rw [relabel_image_reattach hx₁, relabel_image_reattach hx₂]
  links_bwd L hL := by
    rcases List.mem_append.1 hL with h | h
    · rcases copyLinks_relabel hrep (f := fun n k => (α n k).invFun)
        (fun n k _ l hl => (α n k).links_bwd l hl) h with h' | h'
      · exact Or.inl (List.mem_append_left _ h')
      · exact Or.inr (List.mem_append_left _ h')
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 h
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
      obtain ⟨x₁, hx₁⟩ := hε.exists_item (mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩)
      obtain ⟨x₂, hx₂⟩ := hε.exists_item (mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩)
      have hback : ∀ {o : Occurrence} {x : Item Symbol}, ε.item (staged Ψ' Ψ rep) o = some x →
          (image Ψ rep (reattach Ψ rep ε α) (reattachOccurrence Ψ rep ε α o)).relabel
            (copyRelabel rep ε fun n k => (α n k).invFun) = image Ψ rep ε o := by
        intro o x hx
        rw [← relabel_image_reattach hx]
        simp only [Occurrence.relabel]
        rw [copyRelabel_left (fun n k _ m hm => ⟨(α n k).toFun_lt m hm, (α n k).left_inv m hm⟩)
          (image_inst_lt hx)]
      refine Or.inl (List.mem_append_right _ (List.mem_map.2 ⟨l, hl, ?_⟩))
      dsimp only
      rw [hback hx₁, hback hx₂]

/-- **A reattachment has an isomorphic expansion** (the paper's proof of Proposition 4.10,
item 2). -/
theorem isomorphic_expand_reattach {A C : Symbol → Prop}
    (hε : ε.Admissible (staged Ψ' Ψ rep) C) (hrep : ∀ k, (rep k).Admissible Ψ A)
    (α : Nat → ∀ k, Iso (rep k) (rep k)) :
    Isomorphic (expand Ψ rep ε) (expand Ψ rep (reattach Ψ rep ε α)) :=
  ⟨reattachIso hε hrep α⟩

end Expansions

end Staging

end TranscendentalSyntax
