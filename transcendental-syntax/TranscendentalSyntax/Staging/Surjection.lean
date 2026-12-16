import TranscendentalSyntax.Staging.Completeness
import TranscendentalSyntax.Execution.Invariance

/-!
# Expansion is a surjection

This module proves the paper's Theorem 4.7 (`thm:surjection`), item F37 of its appendix on
Lean declarations, except for injectivity: expansion induces a map from the staged classes
to the direct classes that keeps resolvents up to variants and is onto.

* `expandClass` is expansion on classes, for any pieces, once expansion keeps interactions
  accepted. Isomorphic interactions have isomorphic expansions (Lemma 4.5, item 2), so it is
  well defined. `resolvent_expandClass` proves that it keeps resolvents up to variants
  (Lemma 4.5, item 1).
* `Contraction.nonempty`: a contraction exists when each block is isomorphic to a piece.
  `expandClass_surjective`: expansion on classes is onto when every accepted interaction has
  a contraction. The contraction is accepted (Lemma 4.6, item 2), and its expansion is
  isomorphic to the interaction (Lemma 4.6, item 3).
* For executions, the pieces are the classes of the first stage. Their representatives
  stand in for the paper's `δ_κ`, and each block is isomorphic to the representative of its
  class. Two cases:
  * **Closure** (`expandClosed`). The first stage is closed on `A` and the second on `C ⊇ A`.
    Expansion on classes is defined with no condition, and it is onto when no literal of
    `Ψ'` has a symbol of `A` (`expandClosed_surjective`).
  * **Structural maximality** (`expandMaximal`). Both stages run on the same symbols `A`.
    Expansion on classes is defined under (L1) and (L2), and it is onto under (Sep) as well
    (`expandMaximal_surjective`). This is the paper's Theorem 4.7 for its star bracketing,
    with `A` all symbols.

Injectivity under (Rig) is proved in `Staging/Injectivity.lean` (`expandMaximal_bijective`,
`expandClosed_bijective`).
-/

namespace TranscendentalSyntax

universe u u' w v

namespace Staging

open Interaction

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v}

/-! ### Contractions exist -/

section Existence

variable {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol} {A : Symbol → Prop}
  {rep : K → Interaction ι} {δ : Interaction (ι' ⊕ ι)}

/-- A nonempty interaction has a contraction when the block of each instance of the first
part that starts a unit is isomorphic to some piece. -/
theorem Contraction.nonempty (hne : δ.instances ≠ [])
    (h : ∀ s i, δ.instances[s]? = some (.inr i) → Starts Ψ' Ψ A δ s →
      ∃ k, Isomorphic (blockOf Ψ' Ψ A δ s) (rep k)) :
    Nonempty (Contraction Ψ' Ψ A rep δ) := by
  have hd : Nonempty (ι' ⊕ K) := by
    obtain ⟨x, rest, hx⟩ := List.exists_cons_of_ne_nil hne
    have h0 : δ.instances[0]? = some x := by simp [hx]
    cases x with
    | inl j => exact ⟨.inl j⟩
    | inr i =>
        obtain ⟨k, -⟩ := h 0 i h0 starts_zero
        exact ⟨.inr k⟩
  have hspec : ∀ s, ∃ d : (ι' ⊕ K) × (Nat → Nat) × (Nat → Nat),
      (∀ j, δ.instances[s]? = some (.inl j) →
        d.fst = .inl j ∧ d.snd.fst 0 = 0 ∧ d.snd.snd 0 = 0) ∧
      (∀ i, δ.instances[s]? = some (.inr i) → Starts Ψ' Ψ A δ s →
        ∃ k, d.fst = .inr k ∧
          ∃ e : Iso (blockOf Ψ' Ψ A δ s) (rep k), e.toFun = d.snd.fst ∧ e.invFun = d.snd.snd) := by
    intro s
    cases hs : δ.instances[s]? with
    | none => exact ⟨(Classical.choice hd, id, id), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    | some x =>
        cases x with
        | inl j =>
            refine ⟨(.inl j, id, id), fun j' h => ?_, (fun _ h => nomatch h)⟩
            cases h
            exact ⟨rfl, rfl, rfl⟩
        | inr i =>
            by_cases hst : Starts Ψ' Ψ A δ s
            · obtain ⟨k, ⟨e⟩⟩ := h s i hs hst
              exact ⟨(.inr k, e.toFun, e.invFun), (fun _ h => nomatch h),
                fun _ _ _ => ⟨k, rfl, e, rfl, rfl⟩⟩
            · exact ⟨(Classical.choice hd, id, id), (fun _ h => nomatch h),
                fun _ _ h' => absurd h' hst⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hspec
  exact ⟨{
    pick := fun s => (f s).fst
    fwd := fun s => (f s).snd.fst
    bwd := fun s => (f s).snd.snd
    pick_inl := fun s j h => ((hf s).1 j h).1
    fwd_inl := fun s j h => ((hf s).1 j h).2.1
    bwd_inl := fun s j h => ((hf s).1 j h).2.2
    inr := fun s i h hst => (hf s).2 i h hst }⟩

end Existence

/-! ### Expansion on classes -/

section Classes

variable {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol} {rep : K → Interaction ι}
  {A C : Symbol → Prop} {c : Completion} [DecidableEq Symbol]

/-- Expansion on classes: the class of the expansion of a member. It needs expansion to
keep interactions accepted (`hexp`), and the pieces to be admissible on `A`, so that
isomorphic members have isomorphic expansions (Lemma 4.5, item 2). -/
noncomputable def expandClass (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hexp : ∀ ε : Interaction (ι' ⊕ K), ε.Accepted (staged Ψ' Ψ rep) C c →
      (expand Ψ rep ε).Accepted (direct Ψ' Ψ) C c) :
    Execution (staged Ψ' Ψ rep) C c → Execution (direct Ψ' Ψ) C c :=
  Quotient.lift (fun ε => Execution.mk (direct Ψ' Ψ) C c (expand Ψ rep ε.1) (hexp ε.1 ε.2))
    fun ε ε' h => (Execution.mk_eq_mk_iff _ _).2
      (Isomorphic.expand ε.2.admissible ε'.2.admissible hrep h)

theorem expandClass_mk (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hexp : ∀ ε : Interaction (ι' ⊕ K), ε.Accepted (staged Ψ' Ψ rep) C c →
      (expand Ψ rep ε).Accepted (direct Ψ' Ψ) C c)
    {ε : Interaction (ι' ⊕ K)} (hε : ε.Accepted (staged Ψ' Ψ rep) C c) :
    expandClass hrep hexp (Execution.mk _ C c ε hε) =
      Execution.mk _ C c (expand Ψ rep ε) (hexp ε hε) := rfl

/-- **Lemma 4.5, item 1, on classes.** The resolvent of the expansion of a class is a
variant of the resolvent of the class. -/
theorem resolvent_expandClass (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hreps : ∀ k, (rep k).Solvable Ψ)
    (hexp : ∀ ε : Interaction (ι' ⊕ K), ε.Accepted (staged Ψ' Ψ rep) C c →
      (expand Ψ rep ε).Accepted (direct Ψ' Ψ) C c)
    (κ : Execution (staged Ψ' Ψ rep) C c) :
    Clause.Variant (Execution.resolvent (direct Ψ' Ψ) C c (expandClass hrep hexp κ))
      (Execution.resolvent (staged Ψ' Ψ rep) C c κ) := by
  induction κ using Quotient.ind with
  | _ ε =>
    obtain ⟨ε, hε⟩ := ε
    exact (Execution.resolvent_mk_variant (hexp ε hε)).trans
      ((variant_resolvent_expand (fun _ ho => hε.admissible.exists_item ho) hreps
        (fun k _ hu => (hrep k).inst_lt_of_mem_endpoints hu) hε.solvable).trans
          (Execution.resolvent_mk_variant hε).symm)

/-- Expansion on classes is onto when every accepted interaction over the direct programme
has a contraction: the class of the contraction goes to the class of the interaction. -/
theorem expandClass_surjective (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hreps : ∀ k, (rep k).Solvable Ψ)
    (hexp : ∀ ε : Interaction (ι' ⊕ K), ε.Accepted (staged Ψ' Ψ rep) C c →
      (expand Ψ rep ε).Accepted (direct Ψ' Ψ) C c)
    (hcon : ∀ δ : Interaction (ι' ⊕ ι), δ.Accepted (direct Ψ' Ψ) C c →
      Nonempty (Contraction Ψ' Ψ A rep δ)) :
    Function.Surjective (expandClass hrep hexp) := by
  intro κ
  induction κ using Quotient.ind with
  | _ δ =>
    obtain ⟨δ, hδ⟩ := δ
    obtain ⟨con⟩ := hcon δ hδ
    have hε : con.contracted.Accepted (staged Ψ' Ψ rep) C c :=
      ⟨con.admissible hδ.admissible hδ.solvable hrep hreps,
        con.solvable hδ.admissible hδ.solvable hrep hreps,
        con.complete hδ.admissible hrep hδ.complete⟩
    refine ⟨Execution.mk _ C c con.contracted hε, ?_⟩
    rw [expandClass_mk]
    exact (Execution.mk_eq_mk_iff _ _).2 ⟨(con.iso hδ.admissible hrep).symm⟩

/-- **Lemma 4.5, items 1 and 3, closure.** Expansion keeps interactions accepted under
closure, with no condition. -/
theorem accepted_expand_closed (hAC : ∀ x, A x → C x) (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hreps : ∀ k, (rep k).Solvable Ψ) {ε : Interaction (ι' ⊕ K)}
    (hε : ε.Accepted (staged Ψ' Ψ rep) C .closed) :
    (expand Ψ rep ε).Accepted (direct Ψ' Ψ) C .closed := by
  have hεv : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x :=
    fun _ ho => hε.admissible.exists_item ho
  have hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length :=
    fun k _ hu => (hrep k).inst_lt_of_mem_endpoints hu
  exact ⟨admissible_expand hAC hε.admissible hrep,
    (solvable_expand_iff hεv hreps hrepv).2 hε.solvable,
    complete_expand_closed hεv hrepv hε.complete⟩

/-- **Lemma 4.5, items 1 and 3, structural maximality.** Expansion keeps interactions
accepted under (L1) and (L2), when the pieces are accepted on `A` and `A = C`. -/
theorem accepted_expand_maximal (hCA : ∀ x, C x → A x) (hAC : ∀ x, A x → C x)
    (hL1 : KeepsPartners Ψ' Ψ rep C) (hL2 : FindsPartners Ψ' Ψ rep C)
    (hrep : ∀ k, (rep k).Accepted Ψ A .maximal) {ε : Interaction (ι' ⊕ K)}
    (hε : ε.Accepted (staged Ψ' Ψ rep) C .maximal) :
    (expand Ψ rep ε).Accepted (direct Ψ' Ψ) C .maximal := by
  have hεv : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x :=
    fun _ ho => hε.admissible.exists_item ho
  have hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length :=
    fun k _ hu => (hrep k).admissible.inst_lt_of_mem_endpoints hu
  exact ⟨admissible_expand hAC hε.admissible fun k => (hrep k).admissible,
    (solvable_expand_iff hεv (fun k => (hrep k).solvable) hrepv).2 hε.solvable,
    complete_expand_maximal hCA hL1 hL2 (fun k => (hrep k).complete) hεv hrepv hε.complete⟩

end Classes

/-! ### Executions -/

section Executions

variable {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol} {A C : Symbol → Prop}
  [DecidableEq Symbol]

omit [DecidableEq Symbol] in
/-- Each block of an accepted interaction is isomorphic to the representative of a class of
the first stage, when blocks are accepted. -/
theorem exists_class_of_blocks {c₁ : Completion} {δ : Interaction (ι' ⊕ ι)}
    (h : ∀ s, IsInr δ s → (blockOf Ψ' Ψ A δ s).Accepted Ψ A c₁) :
    ∀ s i, δ.instances[s]? = some (.inr i) → Starts Ψ' Ψ A δ s →
      ∃ κ, Isomorphic (blockOf Ψ' Ψ A δ s) (Execution.rep Ψ A c₁ κ) :=
  fun s i hs _ => ⟨_, Execution.isomorphic_rep Ψ A c₁ _ (h s ⟨i, hs⟩)⟩

/-- **Theorem 4.7, closure: the map.** Expansion on the classes of the staged execution,
with the first stage closed on `A` and the second closed on `C ⊇ A`. -/
noncomputable def expandClosed (hAC : ∀ x, A x → C x) :
    Execution (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed →
      Execution (direct Ψ' Ψ) C .closed :=
  expandClass (fun κ => (Execution.rep_accepted Ψ A .closed κ).admissible)
    fun _ hε => accepted_expand_closed hAC
      (fun κ => (Execution.rep_accepted Ψ A .closed κ).admissible)
      (fun κ => (Execution.rep_accepted Ψ A .closed κ).solvable) hε

/-- **Theorem 4.7, closure: resolvents.** The resolvent of the image of a class is a variant
of the resolvent of the class. -/
theorem resolvent_expandClosed (hAC : ∀ x, A x → C x)
    (κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed) :
    Clause.Variant (Execution.resolvent (direct Ψ' Ψ) C .closed (expandClosed hAC κ))
      (Execution.resolvent _ C .closed κ) :=
  resolvent_expandClass _ (fun κ => (Execution.rep_accepted Ψ A .closed κ).solvable) _ κ

/-- **Theorem 4.7, closure: onto.** When no literal of `Ψ'` has a symbol of `A`, every class
of the direct execution is the image of a class of the staged execution. -/
theorem expandClosed_surjective (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A) :
    Function.Surjective (expandClosed (Ψ' := Ψ') (Ψ := Ψ) hAC) :=
  expandClass_surjective _ (fun κ => (Execution.rep_accepted Ψ A .closed κ).solvable) _
    fun _ hδ => Contraction.nonempty hδ.admissible.nonempty
      (exists_class_of_blocks fun _ hs =>
        ⟨admissible_blockOf hδ.admissible hs, solvable_blockOf hδ.solvable hs,
          complete_blockOf_closed hAC hpriv hδ.admissible hδ.complete hs⟩)

/-- **Theorem 4.7, structural maximality: the map.** Expansion on the classes of the staged
execution, with both stages structurally maximal on `A`, under (L1) and (L2). -/
noncomputable def expandMaximal (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) :
    Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal →
      Execution (direct Ψ' Ψ) A .maximal :=
  expandClass (fun κ => (Execution.rep_accepted Ψ A .maximal κ).admissible)
    fun _ hε => accepted_expand_maximal (fun _ h => h) (fun _ h => h) hL1 hL2
      (Execution.rep_accepted Ψ A .maximal) hε

/-- **Theorem 4.7, structural maximality: resolvents.** The resolvent of the image of a class
is a variant of the resolvent of the class. -/
theorem resolvent_expandMaximal (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal) :
    Clause.Variant (Execution.resolvent (direct Ψ' Ψ) A .maximal (expandMaximal hL1 hL2 κ))
      (Execution.resolvent _ A .maximal κ) :=
  resolvent_expandClass _ (fun κ => (Execution.rep_accepted Ψ A .maximal κ).solvable) _ κ

/-- **Theorem 4.7, structural maximality: onto.** Under (Sep), (L1) and (L2), every class of
the direct execution is the image of a class of the staged execution. -/
theorem expandMaximal_surjective (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) :
    Function.Surjective (expandMaximal hL1 hL2) :=
  expandClass_surjective _ (fun κ => (Execution.rep_accepted Ψ A .maximal κ).solvable) _
    fun _ hδ => Contraction.nonempty hδ.admissible.nonempty
      (exists_class_of_blocks fun _ hs =>
        ⟨admissible_blockOf hδ.admissible hs, solvable_blockOf hδ.solvable hs,
          complete_blockOf_maximal (fun _ h => h) hsep hδ.admissible hδ.complete hs⟩)

end Executions

end Staging

end TranscendentalSyntax
