import TranscendentalSyntax.Staging.Counting
import TranscendentalSyntax.Staging.Injectivity
import TranscendentalSyntax.Staging.Reattachment

/-!
# Counts, hypothesis by hypothesis

This module proves the paper's Proposition 4.10 (`prop:split`, item F39 of its appendix on Lean
declarations), for arbitrary pieces and for the two completions.

* **Item 2, the fibres of expansion.** Take pieces that are exposed (`ExposedPieces`) and
  solvable, no two of them isomorphic, as the representatives of the classes of an execution
  are. Let `e` be an isomorphism from the expansion of `ε₁` to that of `ε₂`, interactions
  admissible over the staged programme. Its restrictions to the
  copies are self-isomorphisms `α n k` of the pieces (`pieceRestrictions`), and `e` descends
  to an isomorphism from the reattachment of `ε₁` by `α` to `ε₂`
  (`isomorphic_reattach_pieceRestrictions`, `exists_reattach_isomorphic`). No condition fixes
  any occurrence. Conversely, a reattachment of an accepted interaction is accepted and has
  an isomorphic expansion (`Staging/Reattachment.lean`). So:
  * the fibre of expansion over the class of the expansion of `ε` consists of the classes of
    the reattachments of `ε` (`expandClass_eq_iff`);
  * it is finite (`exists_list_of_expandClass_eq`): the reattachments move each link end to
    one of finitely many positions;
  * expansion is injective at `ε` exactly when (Rig^exact) holds at `ε`
    (`expandClass_injectiveAt_iff`), and one-to-one when (Rig^exact) holds at every accepted
    interaction (`expandClass_injective_of_rigidAt`);
  * for the completions, when (Rig^exact) holds at the staged classes with a given resolvent
    up to variants, they inject into the direct classes with that resolvent
    (`exists_injective_expand_closed`, `exists_injective_expand_maximal`), and in counts no
    more staged than direct classes have it (`exactlyWith_le_expand_closed`,
    `exactlyWith_le_expand_maximal`).

  The proof is the paper's: the isomorphism maps copies onto copies
  (`Staging/Injectivity.lean`), and its composite with the isomorphism of expansions
  that a reattachment gives restricts to the identity on each copy.
* **Item 1, contraction.** When every accepted interaction over the direct programme has a
  contraction, choosing one for the representative of each class gives a map from the
  classes of the direct execution to those of the staged execution (`contractRep`). It keeps
  resolvents up to variants, expansion inverts it (`expandClass_contractRep`), and it is
  one-to-one (`contractRep_injective`): isomorphic contractions have isomorphic expansions,
  and the expansion of a contraction is isomorphic to the interaction. Under structural
  maximality it needs (Sep) only (`contractMaximal`, `exists_injective_contract_maximal`, in
  counts `exactlyWith_le_separated`); the section of expansion in `Staging/Counting.lean`
  needs (L1) and (L2) as well. Under closure it needs `Private` (`contractClosed`).
* **Item 3, the direction of failure.** For the classes with a given resolvent up to
  variants (the paper's entry `η`):
  * if there is no injection from the direct classes to the staged ones, (Sep) fails
    (`not_separated_of_count`), or under closure `Private` fails (`not_private_of_count`, from
    the injection `exists_injective_with_closed` of `Staging/Counting.lean`);
  * if there is no injection from the staged classes to the direct ones, then (L1) or (L2)
    fails, or (Rig^exact) fails at a staged class (`count_failure_maximal`), and under closure
    (Rig^exact) fails at a staged class (`count_failure_closed`).

Sources. This is the paper's Proposition 4.10 (`prop:split`, item F39 of its appendix on Lean
declarations): "(1) Assume (Sep). Choosing one contraction of each union class gives an
entry-preserving injection `U_η → S_η`, so `|U_η| ≤ |S_η|` for every entry `η`. (2) Assume (L1)
and (L2). The fibre of `q` over the class of `exp(ε)` consists of the classes of the
reattachments of `ε`, and is finite. So `q` is injective at `ε` if and only if (Rig^exact) holds
at `ε`, and under (Rig) it is injective, so that `|S_η| ≤ |U_η|` for every entry `η`. (Sep) is
not needed. (3) Hence, if `|U_η| > |S_η|`, then (Sep) fails; and if `|S_η| > |U_η|`, then (L1) or
(L2) fails, or (Rig^exact) fails at a staged class with entry `η`." Union classes are the classes
of the direct execution, staged classes those of the staged execution, `q` is expansion on
classes (`expandClass`, `expandClosed`, `expandMaximal`), and an entry is a clause up to
variants. The reattachment `ε^α` and (Rig^exact) are defined in the paragraph before the
proposition; here they are `reattach` and `RigidAt` (`Staging/Conditions.lean`).
* The proof of item 1 is the paper's: "If `con(δ₁) ≅ con(δ₂)`, then `δ₁ ≅ δ₂`, since isomorphic
  diagrams have isomorphic expansions (Lemma 4.5(2), which uses no condition)", with Lemma 4.6,
  item 3, `exp(con(δ)) ≅ δ` (`Isomorphic.expand`, `Contraction.iso`).
* The proof of item 2 follows the paper's: "an isomorphism `exp(ε₁) → exp(ε₂)` maps the
  copies, which are the blocks, onto copies of the same `δ_κ`; on each copy it is an
  automorphism `α_v`, and it induces an isomorphism from `ε₁^α` to `ε₂`." The paper gets
  finiteness from "A finite diagram has finitely many automorphisms"; here the reattachments
  are counted by the positions they move link ends to.
* Under (Rig), (Rig^exact) holds at every accepted interaction (`RigidAt.of_rigid`), so
  expansion on classes is one-to-one by `expandClass_injective_of_rigidAt`; this is also
  `expandClass_injective` (`Staging/Injectivity.lean`).

The paper states the proposition for its star bracketing, structural maximality on all
symbols. Its sizes `|U_η|` and `|S_η|` are cardinals of countable sets; here they are compared
by injections, and item 3 is read as: no injection one way. When the numbers are finite, the
forms in counts compare them (`Readings.ExactlyWith.le_of_injective_with`), and item 3 in counts
is their contrapositive. Under closure, expansion needs no condition, and `Private` plays the
part of (Sep).
-/

namespace TranscendentalSyntax

universe u u' w w' v

namespace Readings

variable {Symbol : Type v} {κ : Type w} {κ' : Type w'} {F : κ → Clause Symbol}
  {F' : κ' → Clause Symbol}

/-- **An injection between the indices that carry a variant of a clause compares their
numbers**: if it goes from the indices of `F'` to those of `F`, exactly `n` indices of `F'` and
exactly `m` of `F` carry a variant of `η`, then `n ≤ m`. -/
theorem ExactlyWith.le_of_injective_with {η : Clause Symbol}
    (f : {k' // Clause.Variant (F' k') η} → {k // Clause.Variant (F k) η})
    (hf : Function.Injective f) {n m : Nat} (h' : ExactlyWith F' η n) (h : ExactlyWith F η m) :
    n ≤ m := by
  obtain ⟨L', hL', rfl, hmem'⟩ := h'
  obtain ⟨L, -, rfl, hmem⟩ := h
  have hnd : (L'.pmap (fun k' hk' => (f ⟨k', hk'⟩).1) fun k' hk' => (hmem' k').2 hk').Nodup := by
    rw [List.Nodup, List.pairwise_pmap]
    exact hL'.imp fun hab _ _ e => hab (congrArg Subtype.val (hf (Subtype.ext e)))
  have hsub : (L'.pmap (fun k' hk' => (f ⟨k', hk'⟩).1) fun k' hk' => (hmem' k').2 hk') ⊆ L := by
    intro k hk
    obtain ⟨k', hk', rfl⟩ := List.mem_pmap.1 hk
    exact (hmem _).1 (f _).2
  simpa using hnd.length_le_of_subset hsub

end Readings

namespace Staging

open Interaction

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v}

/-! ### Isomorphisms of expansions descend to reattachments -/

section Descent

variable [DecidableEq Symbol] {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
  {rep : K → Interaction ι} {A C : Symbol → Prop} {ε₁ ε₂ : Interaction (ι' ⊕ K)}

/-- The restrictions of an isomorphism of expansions to the copies of the pieces, as
self-isomorphisms of the pieces (`pieceIso`); the identity at the other instances. -/
noncomputable def pieceRestrictions (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (hinj : ∀ k k', Isomorphic (rep k) (rep k') → k = k')
    (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂)) (n : Nat) (k : K) : Iso (rep k) (rep k) := by
  classical
  exact if h : ε₁.instances[n]? = some (.inr k) then
    pieceIso hp hAC hε₁ hε₂ e h (by
      rw [label_copyImage hp hAC hε₁ hε₂ hinj e (List.getElem?_eq_some_iff.1 h).1]
      exact h)
  else Iso.refl _

theorem pieceRestrictions_toFun (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (hinj : ∀ k k', Isomorphic (rep k) (rep k') → k = k')
    (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂)) {n : Nat} {k : K}
    (h : ε₁.instances[n]? = some (.inr k)) :
    (pieceRestrictions hp hAC hε₁ hε₂ hinj e n k).toFun = pieceFun e n := by
  unfold pieceRestrictions
  rw [dite_eq_left h]
  rfl

/-- An isomorphism of expansions descends to an isomorphism from the reattachment of `ε₁` by
any self-isomorphisms that agree with its restrictions to the copies. -/
theorem isomorphic_reattach_of_toFun (hp : ExposedPieces Ψ rep A)
    (hsol : ∀ k, (rep k).Solvable Ψ) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (hinj : ∀ k k', Isomorphic (rep k) (rep k') → k = k')
    (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂)) {α : Nat → ∀ k, Iso (rep k) (rep k)}
    (hα : ∀ n k, ε₁.instances[n]? = some (.inr k) → (α n k).toFun = pieceFun e n) :
    Isomorphic (reattach Ψ rep ε₁ α) ε₂ := by
  have hε₁' := admissible_reattach hsol hε₁ α
  let E : Iso (expand Ψ rep (reattach Ψ rep ε₁ α)) (expand Ψ rep ε₂) :=
    (reattachIso hε₁ hp.admissible α).symm.trans e
  refine isomorphic_of_expand_fix hp hAC hε₁' hε₂ hinj E fun n k hn u hu => ?_
  have hn₁ : ε₁.instances[n]? = some (.inr k) := hn
  have hlt := inst_lt_of_mem_unlinked hu
  have hinv : (α n k).invFun u.inst < (rep k).instances.length := (α n k).invFun_lt _ hlt
  obtain ⟨s', hs', hm', he⟩ :=
    toFun_offset_add hp hAC hε₁ hε₂ e hn₁ (m := (α n k).invFun u.inst) (by simpa using hinv)
  have hpf : pieceFun e n ((α n k).invFun u.inst) = u.inst := by
    rw [← hα n k hn₁]
    exact (α n k).right_inv _ hlt
  rw [hpf] at hm' he
  have hE : E.toFun (offset rep ε₁ n + u.inst) = offset rep ε₂ (copyImage e n) + u.inst := by
    show e.toFun (copyRelabel rep ε₁ (fun n k => (α n k).invFun) (offset rep ε₁ n + u.inst)) = _
    rw [copyRelabel_inr hn₁ hlt, he]
  show (locate (widths rep ε₂) (E.toFun (offset rep ε₁ n + u.inst))).2 = u.inst
  rw [hE, locate_offset rep hs' hm']

/-- **Proposition 4.10, item 2: an isomorphism of expansions descends to a reattachment.** An
isomorphism from the expansion of `ε₁` to that of `ε₂` maps the copies onto copies of the same
pieces; its restrictions to the copies are self-isomorphisms of the pieces, and it descends to
an isomorphism from the reattachment of `ε₁` by them to `ε₂`. The pieces are exposed and
solvable, and distinct pieces are not isomorphic; no condition fixes any occurrence. -/
theorem isomorphic_reattach_pieceRestrictions (hp : ExposedPieces Ψ rep A)
    (hsol : ∀ k, (rep k).Solvable Ψ) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (hinj : ∀ k k', Isomorphic (rep k) (rep k') → k = k')
    (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂)) :
    Isomorphic (reattach Ψ rep ε₁ (pieceRestrictions hp hAC hε₁ hε₂ hinj e)) ε₂ :=
  isomorphic_reattach_of_toFun hp hsol hAC hε₁ hε₂ hinj e fun _ _ h =>
    pieceRestrictions_toFun hp hAC hε₁ hε₂ hinj e h

/-- **Proposition 4.10, item 2: isomorphic expansions.** Interactions with isomorphic
expansions are isomorphic up to a reattachment. -/
theorem exists_reattach_isomorphic (hp : ExposedPieces Ψ rep A)
    (hsol : ∀ k, (rep k).Solvable Ψ) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (hinj : ∀ k k', Isomorphic (rep k) (rep k') → k = k')
    (h : Isomorphic (expand Ψ rep ε₁) (expand Ψ rep ε₂)) :
    ∃ α : Nat → ∀ k, Iso (rep k) (rep k), Isomorphic (reattach Ψ rep ε₁ α) ε₂ := by
  obtain ⟨e⟩ := h
  exact ⟨_, isomorphic_reattach_pieceRestrictions hp hsol hAC hε₁ hε₂ hinj e⟩

end Descent

/-! ### Finitely many reattachments -/

/-- All lists of links obtained from a list of links by moving each end to a position below
its bound, at the same instance. -/
def linkMoves (b : Occurrence → Nat) : List Link → List (List Link)
  | [] => [[]]
  | l :: ls => (linkMoves b ls).flatMap fun t =>
      (List.range (b l.1)).flatMap fun p => (List.range (b l.2)).map fun q =>
        ((⟨l.1.inst, p⟩ : Occurrence), (⟨l.2.inst, q⟩ : Occurrence)) :: t

theorem map_mem_linkMoves (b : Occurrence → Nat) (g : Occurrence → Occurrence)
    (hg : ∀ o, (g o).inst = o.inst ∧ (g o).pos < b o) :
    ∀ ls : List Link, ls.map (fun l => (g l.1, g l.2)) ∈ linkMoves b ls
  | [] => by simp [linkMoves]
  | l :: ls => by
      have key : ∀ o, (⟨o.inst, (g o).pos⟩ : Occurrence) = g o := fun o => by
        rw [← (hg o).1]
      rw [List.map_cons, linkMoves]
      exact List.mem_flatMap.2 ⟨_, map_mem_linkMoves b g hg ls,
        List.mem_flatMap.2 ⟨(g l.1).pos, List.mem_range.2 (hg l.1).2,
          List.mem_map.2 ⟨(g l.2).pos, List.mem_range.2 (hg l.2).2, by rw [key, key]⟩⟩⟩

/-! ### The fibres of expansion on classes -/

section Classes

variable [DecidableEq Symbol] {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
  {rep : K → Interaction ι} {A C : Symbol → Prop} {c : Completion}

/-- The class of a reattachment has the same image as the class of the interaction. -/
theorem expandClass_reattach (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hexp : ∀ ε : Interaction (ι' ⊕ K), ε.Accepted (staged Ψ' Ψ rep) C c →
      (expand Ψ rep ε).Accepted (direct Ψ' Ψ) C c)
    (hsol : ∀ k, (rep k).Solvable Ψ) {ε : Interaction (ι' ⊕ K)}
    (hε : ε.Accepted (staged Ψ' Ψ rep) C c) (α : Nat → ∀ k, Iso (rep k) (rep k)) :
    expandClass hrep hexp (Execution.mk _ C c (reattach Ψ rep ε α) (accepted_reattach hsol hε α)) =
      expandClass hrep hexp (Execution.mk _ C c ε hε) := by
  rw [expandClass_mk, expandClass_mk]
  exact (Execution.mk_eq_mk_iff _ _).2 (isomorphic_expand_reattach hε.admissible hrep α).symm

/-- **Proposition 4.10, item 2: the fibre.** The classes with the same image as the class of
`ε` are the classes of the reattachments of `ε`. -/
theorem expandClass_eq_iff (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hexp : ∀ ε : Interaction (ι' ⊕ K), ε.Accepted (staged Ψ' Ψ rep) C c →
      (expand Ψ rep ε).Accepted (direct Ψ' Ψ) C c)
    (hp : ExposedPieces Ψ rep A) (hsol : ∀ k, (rep k).Solvable Ψ) (hAC : ∀ x, A x → C x)
    (hinj : ∀ k k', Isomorphic (rep k) (rep k') → k = k') {ε : Interaction (ι' ⊕ K)}
    (hε : ε.Accepted (staged Ψ' Ψ rep) C c) (κ : Execution (staged Ψ' Ψ rep) C c) :
    expandClass hrep hexp κ = expandClass hrep hexp (Execution.mk _ C c ε hε) ↔
      ∃ α : Nat → ∀ k, Iso (rep k) (rep k),
        κ = Execution.mk _ C c (reattach Ψ rep ε α) (accepted_reattach hsol hε α) := by
  constructor
  · induction κ using Quotient.ind with
    | _ ε₂ =>
      obtain ⟨ε₂, hε₂⟩ := ε₂
      intro h
      have h' : Isomorphic (expand Ψ rep ε₂) (expand Ψ rep ε) :=
        (Execution.mk_eq_mk_iff (hexp ε₂ hε₂) (hexp ε hε)).1 h
      obtain ⟨e⟩ := h'.symm
      exact ⟨pieceRestrictions hp hAC hε.admissible hε₂.admissible hinj e,
        (Execution.mk_eq_mk_iff _ _).2 (isomorphic_reattach_pieceRestrictions hp hsol hAC
          hε.admissible hε₂.admissible hinj e).symm⟩
  · rintro ⟨α, rfl⟩
    exact expandClass_reattach hrep hexp hsol hε α

/-- **Proposition 4.10, item 2: the fibre is finite.** Finitely many classes have the same image
as the class of `ε`. -/
theorem exists_list_of_expandClass_eq (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hexp : ∀ ε : Interaction (ι' ⊕ K), ε.Accepted (staged Ψ' Ψ rep) C c →
      (expand Ψ rep ε).Accepted (direct Ψ' Ψ) C c)
    (hp : ExposedPieces Ψ rep A) (hsol : ∀ k, (rep k).Solvable Ψ) (hAC : ∀ x, A x → C x)
    (hinj : ∀ k k', Isomorphic (rep k) (rep k') → k = k') {ε : Interaction (ι' ⊕ K)}
    (hε : ε.Accepted (staged Ψ' Ψ rep) C c) :
    ∃ L : List (Execution (staged Ψ' Ψ rep) C c), ∀ κ,
      expandClass hrep hexp κ = expandClass hrep hexp (Execution.mk _ C c ε hε) → κ ∈ L := by
  classical
  let b : Occurrence → Nat := fun o =>
    match ε.instances[o.inst]? with
    | some (.inr k) => o.pos + 1 + ((rep k).unlinked Ψ).length
    | _ => o.pos + 1
  refine ⟨(linkMoves b ε.links).filterMap fun ls =>
    if h : (⟨ε.instances, ls⟩ : Interaction (ι' ⊕ K)).Accepted (staged Ψ' Ψ rep) C c then
      some (Execution.mk _ C c _ h) else none, fun κ hκ => ?_⟩
  obtain ⟨α, rfl⟩ := (expandClass_eq_iff hrep hexp hp hsol hAC hinj hε κ).1 hκ
  refine List.mem_filterMap.2 ⟨(reattach Ψ rep ε α).links,
    map_mem_linkMoves b (reattachOccurrence Ψ rep ε α)
      (fun o => ⟨reattachOccurrence_inst o, reattachOccurrence_lt o⟩) ε.links, ?_⟩
  have hacc : (⟨ε.instances, (reattach Ψ rep ε α).links⟩ : Interaction (ι' ⊕ K)).Accepted
      (staged Ψ' Ψ rep) C c := accepted_reattach hsol hε α
  rw [dite_eq_left hacc]
  rfl

/-- **Proposition 4.10, item 2: injectivity at `ε`.** Expansion on classes is injective at the
class of `ε` exactly when (Rig^exact) holds at `ε`. -/
theorem expandClass_injectiveAt_iff (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hexp : ∀ ε : Interaction (ι' ⊕ K), ε.Accepted (staged Ψ' Ψ rep) C c →
      (expand Ψ rep ε).Accepted (direct Ψ' Ψ) C c)
    (hp : ExposedPieces Ψ rep A) (hsol : ∀ k, (rep k).Solvable Ψ) (hAC : ∀ x, A x → C x)
    (hinj : ∀ k k', Isomorphic (rep k) (rep k') → k = k') {ε : Interaction (ι' ⊕ K)}
    (hε : ε.Accepted (staged Ψ' Ψ rep) C c) :
    (∀ κ, expandClass hrep hexp κ = expandClass hrep hexp (Execution.mk _ C c ε hε) →
      κ = Execution.mk _ C c ε hε) ↔ RigidAt Ψ rep ε := by
  constructor
  · intro h α
    exact (Execution.mk_eq_mk_iff _ _).1 (h _ (expandClass_reattach hrep hexp hsol hε α))
  · intro hrig κ hκ
    obtain ⟨α, rfl⟩ := (expandClass_eq_iff hrep hexp hp hsol hAC hinj hε κ).1 hκ
    exact (Execution.mk_eq_mk_iff _ _).2 (hrig α)

/-- Expansion on classes is one-to-one when (Rig^exact) holds at every accepted interaction
over the staged programme. By `RigidAt.of_rigid`, (Rig) is such a case. -/
theorem expandClass_injective_of_rigidAt (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hexp : ∀ ε : Interaction (ι' ⊕ K), ε.Accepted (staged Ψ' Ψ rep) C c →
      (expand Ψ rep ε).Accepted (direct Ψ' Ψ) C c)
    (hp : ExposedPieces Ψ rep A) (hsol : ∀ k, (rep k).Solvable Ψ) (hAC : ∀ x, A x → C x)
    (hinj : ∀ k k', Isomorphic (rep k) (rep k') → k = k')
    (hrig : ∀ ε : Interaction (ι' ⊕ K), ε.Accepted (staged Ψ' Ψ rep) C c → RigidAt Ψ rep ε) :
    Function.Injective (expandClass hrep hexp) := by
  intro κ₁ κ₂ h
  induction κ₂ using Quotient.ind with
  | _ ε =>
    obtain ⟨ε, hε⟩ := ε
    exact (expandClass_injectiveAt_iff hrep hexp hp hsol hAC hinj hε).2 (hrig ε hε) κ₁ h

end Classes

/-! ### Contraction on classes -/

section Contraction

variable [DecidableEq Symbol] {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
  {rep : K → Interaction ι} {A C : Symbol → Prop} {c : Completion}

/-- A contraction of the representative of a class, chosen. -/
noncomputable def chosenContraction
    (hcon : ∀ δ : Interaction (ι' ⊕ ι), δ.Accepted (direct Ψ' Ψ) C c →
      Nonempty (Contraction Ψ' Ψ A rep δ))
    (κ : Execution (direct Ψ' Ψ) C c) :
    Contraction Ψ' Ψ A rep (Execution.rep (direct Ψ' Ψ) C c κ) :=
  Classical.choice (hcon _ (Execution.rep_accepted _ C c κ))

theorem accepted_chosenContraction (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hreps : ∀ k, (rep k).Solvable Ψ)
    (hcon : ∀ δ : Interaction (ι' ⊕ ι), δ.Accepted (direct Ψ' Ψ) C c →
      Nonempty (Contraction Ψ' Ψ A rep δ))
    (κ : Execution (direct Ψ' Ψ) C c) :
    (chosenContraction hcon κ).contracted.Accepted (staged Ψ' Ψ rep) C c :=
  have hδ := Execution.rep_accepted (direct Ψ' Ψ) C c κ
  ⟨(chosenContraction hcon κ).admissible hδ.admissible hδ.solvable hrep hreps,
    (chosenContraction hcon κ).solvable hδ.admissible hδ.solvable hrep hreps,
    (chosenContraction hcon κ).complete hδ.admissible hrep hδ.complete⟩

/-- **Proposition 4.10, item 1: the map.** The class of a chosen contraction of the
representative of each class of the direct execution. -/
noncomputable def contractRep (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hreps : ∀ k, (rep k).Solvable Ψ)
    (hcon : ∀ δ : Interaction (ι' ⊕ ι), δ.Accepted (direct Ψ' Ψ) C c →
      Nonempty (Contraction Ψ' Ψ A rep δ))
    (κ : Execution (direct Ψ' Ψ) C c) : Execution (staged Ψ' Ψ rep) C c :=
  Execution.mk _ C c (chosenContraction hcon κ).contracted
    (accepted_chosenContraction hrep hreps hcon κ)

omit [DecidableEq Symbol] in
theorem isomorphic_expand_chosenContraction (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hcon : ∀ δ : Interaction (ι' ⊕ ι), δ.Accepted (direct Ψ' Ψ) C c →
      Nonempty (Contraction Ψ' Ψ A rep δ))
    (κ : Execution (direct Ψ' Ψ) C c) :
    Isomorphic (Execution.rep (direct Ψ' Ψ) C c κ)
      (expand Ψ rep (chosenContraction hcon κ).contracted) :=
  ⟨(chosenContraction hcon κ).iso (Execution.rep_accepted _ C c κ).admissible hrep⟩

/-- **Proposition 4.10, item 1: resolvents.** The chosen contraction keeps the resolvent up to
variants. -/
theorem resolvent_contractRep (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hreps : ∀ k, (rep k).Solvable Ψ)
    (hcon : ∀ δ : Interaction (ι' ⊕ ι), δ.Accepted (direct Ψ' Ψ) C c →
      Nonempty (Contraction Ψ' Ψ A rep δ))
    (κ : Execution (direct Ψ' Ψ) C c) :
    Clause.Variant (Execution.resolvent _ C c (contractRep hrep hreps hcon κ))
      (Execution.resolvent _ C c κ) :=
  have hδ := Execution.rep_accepted (direct Ψ' Ψ) C c κ
  (Execution.resolvent_mk_variant _).trans
    ((chosenContraction hcon κ).resolvent_variant hδ.admissible hδ.solvable hrep hreps)

/-- **Proposition 4.10, item 1: one-to-one.** Distinct classes have non-isomorphic
contractions: isomorphic contractions have isomorphic expansions (Lemma 4.5, item 2), and the
expansion of a contraction is isomorphic to the interaction (Lemma 4.6, item 3). -/
theorem contractRep_injective (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hreps : ∀ k, (rep k).Solvable Ψ)
    (hcon : ∀ δ : Interaction (ι' ⊕ ι), δ.Accepted (direct Ψ' Ψ) C c →
      Nonempty (Contraction Ψ' Ψ A rep δ)) :
    Function.Injective (contractRep hrep hreps hcon) := by
  intro κ₁ κ₂ h
  have hc := (Execution.mk_eq_mk_iff _ _).1 h
  have he := Isomorphic.expand (accepted_chosenContraction hrep hreps hcon κ₁).admissible
    (accepted_chosenContraction hrep hreps hcon κ₂).admissible hrep hc
  exact eq_of_isomorphic_rep ((isomorphic_expand_chosenContraction hrep hcon κ₁).trans
    (he.trans (isomorphic_expand_chosenContraction hrep hcon κ₂).symm))

/-- Expansion inverts the chosen contraction. -/
theorem expandClass_contractRep (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hreps : ∀ k, (rep k).Solvable Ψ)
    (hcon : ∀ δ : Interaction (ι' ⊕ ι), δ.Accepted (direct Ψ' Ψ) C c →
      Nonempty (Contraction Ψ' Ψ A rep δ))
    (hexp : ∀ ε : Interaction (ι' ⊕ K), ε.Accepted (staged Ψ' Ψ rep) C c →
      (expand Ψ rep ε).Accepted (direct Ψ' Ψ) C c)
    (κ : Execution (direct Ψ' Ψ) C c) :
    expandClass hrep hexp (contractRep hrep hreps hcon κ) = κ := by
  have h : Execution.mk _ C c (expand Ψ rep (chosenContraction hcon κ).contracted)
      (hexp _ (accepted_chosenContraction hrep hreps hcon κ)) =
      Execution.mk _ C c (Execution.rep _ C c κ) (Execution.rep_accepted _ C c κ) :=
    (Execution.mk_eq_mk_iff _ _).2 (isomorphic_expand_chosenContraction hrep hcon κ).symm
  exact h.trans (Execution.mk_out _ C c κ)

end Contraction

/-! ### Closure -/

section Closure

variable [DecidableEq Symbol] {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
  {A C : Symbol → Prop}

/-- **Proposition 4.10, item 2, closure: the fibre.** -/
theorem expandClosed_eq_iff (hAC : ∀ x, A x → C x)
    {ε : Interaction (ι' ⊕ Execution Ψ A .closed)}
    (hε : ε.Accepted (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed)
    (κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed) :
    expandClosed hAC κ = expandClosed hAC (Execution.mk _ C .closed ε hε) ↔
      ∃ α : Nat → ∀ k, Iso (Execution.rep Ψ A .closed k) (Execution.rep Ψ A .closed k),
        κ = Execution.mk _ C .closed (reattach Ψ (Execution.rep Ψ A .closed) ε α)
          (accepted_reattach (fun k => (Execution.rep_accepted Ψ A .closed k).solvable) hε α) :=
  expandClass_eq_iff _ _
    (ExposedPieces.of_accepted (by intro h; cases h) (Execution.rep_accepted Ψ A .closed))
    (fun k => (Execution.rep_accepted Ψ A .closed k).solvable) hAC
    (fun _ _ => eq_of_isomorphic_rep) hε κ

/-- **Proposition 4.10, item 2, closure: the fibre is finite.** -/
theorem exists_list_of_expandClosed_eq (hAC : ∀ x, A x → C x)
    {ε : Interaction (ι' ⊕ Execution Ψ A .closed)}
    (hε : ε.Accepted (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed) :
    ∃ L : List (Execution (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed), ∀ κ,
      expandClosed hAC κ = expandClosed hAC (Execution.mk _ C .closed ε hε) → κ ∈ L :=
  exists_list_of_expandClass_eq _ _
    (ExposedPieces.of_accepted (by intro h; cases h) (Execution.rep_accepted Ψ A .closed))
    (fun k => (Execution.rep_accepted Ψ A .closed k).solvable) hAC
    (fun _ _ => eq_of_isomorphic_rep) hε

/-- **Proposition 4.10, item 2, closure: injectivity at `ε`.** -/
theorem expandClosed_injectiveAt_iff (hAC : ∀ x, A x → C x)
    {ε : Interaction (ι' ⊕ Execution Ψ A .closed)}
    (hε : ε.Accepted (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed) :
    (∀ κ, expandClosed hAC κ = expandClosed hAC (Execution.mk _ C .closed ε hε) →
      κ = Execution.mk _ C .closed ε hε) ↔ RigidAt Ψ (Execution.rep Ψ A .closed) ε :=
  expandClass_injectiveAt_iff _ _
    (ExposedPieces.of_accepted (by intro h; cases h) (Execution.rep_accepted Ψ A .closed))
    (fun k => (Execution.rep_accepted Ψ A .closed k).solvable) hAC
    (fun _ _ => eq_of_isomorphic_rep) hε

/-- **Proposition 4.10, item 1, closure: the map.** Under `Private`, a chosen contraction of the
representative of each class. -/
noncomputable def contractClosed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A) :
    Execution (direct Ψ' Ψ) C .closed →
      Execution (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed :=
  contractRep (fun κ => (Execution.rep_accepted Ψ A .closed κ).admissible)
    (fun κ => (Execution.rep_accepted Ψ A .closed κ).solvable)
    fun _ hδ => Contraction.nonempty hδ.admissible.nonempty
      (exists_class_of_blocks fun _ hs =>
        ⟨admissible_blockOf hδ.admissible hs, solvable_blockOf hδ.solvable hs,
          complete_blockOf_closed hAC hpriv hδ.admissible hδ.complete hs⟩)

/-- **Proposition 4.10, item 1, closure.** The map keeps resolvents up to variants. -/
theorem resolvent_contractClosed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A)
    (κ : Execution (direct Ψ' Ψ) C .closed) :
    Clause.Variant (Execution.resolvent _ C .closed (contractClosed hAC hpriv κ))
      (Execution.resolvent _ C .closed κ) :=
  resolvent_contractRep _ _ _ κ

/-- **Proposition 4.10, item 1, closure.** The map is one-to-one. -/
theorem contractClosed_injective (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A) :
    Function.Injective (contractClosed (Ψ := Ψ) hAC hpriv) :=
  contractRep_injective _ _ _

/-- Expansion inverts the map. -/
theorem expandClosed_contractClosed (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A)
    (κ : Execution (direct Ψ' Ψ) C .closed) :
    expandClosed hAC (contractClosed hAC hpriv κ) = κ :=
  expandClass_contractRep _ _ _ _ κ

/-- **Proposition 4.10, item 2, closure, by resolvent.** When (Rig^exact) holds at the
representative of every staged class with a given resolvent up to variants, those classes
inject into the classes of the direct execution with that resolvent. -/
theorem exists_injective_expand_closed (hAC : ∀ x, A x → C x) (η : Clause Symbol)
    (hrig : ∀ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed,
      Clause.Variant (Execution.resolvent _ C .closed κ) η →
        RigidAt Ψ (Execution.rep Ψ A .closed) (Execution.rep _ C .closed κ)) :
    ∃ f : {κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed //
          Clause.Variant (Execution.resolvent _ C .closed κ) η} →
        {κ : Execution (direct Ψ' Ψ) C .closed //
          Clause.Variant (Execution.resolvent _ C .closed κ) η},
      Function.Injective f := by
  refine ⟨fun κ => ⟨expandClosed hAC κ.1, (resolvent_expandClosed hAC κ.1).trans κ.2⟩, ?_⟩
  intro κ₁ κ₂ h
  apply Subtype.ext
  have hq : expandClosed hAC κ₁.1 = expandClosed hAC κ₂.1 := congrArg Subtype.val h
  have hmk := Execution.mk_out _ C .closed κ₂.1
  have hat := (expandClosed_injectiveAt_iff hAC (Execution.rep_accepted _ C .closed κ₂.1)).2
    (hrig κ₂.1 κ₂.2)
  have := hat κ₁.1 (hq.trans (congrArg (expandClosed hAC) hmk.symm))
  exact this.trans hmk

/-- **Proposition 4.10, item 2, closure, in counts.** When (Rig^exact) holds at the
representative of every staged class whose resolvent is a variant of `η`, if exactly `m` staged
classes and exactly `n` direct classes have such a resolvent, then `m ≤ n`. -/
theorem exactlyWith_le_expand_closed (hAC : ∀ x, A x → C x) {η : Clause Symbol}
    (hrig : ∀ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed,
      Clause.Variant (Execution.resolvent _ C .closed κ) η →
        RigidAt Ψ (Execution.rep Ψ A .closed) (Execution.rep _ C .closed κ)) {n m : Nat}
    (hS : Execution.ExactlyWith (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed η m)
    (hU : Execution.ExactlyWith (direct Ψ' Ψ) C .closed η n) : m ≤ n := by
  obtain ⟨f, hf⟩ := exists_injective_expand_closed hAC η hrig
  exact Readings.ExactlyWith.le_of_injective_with f hf hS hU

/-- **Proposition 4.10, item 3, closure.** If the classes of the direct execution with a given
resolvent do not inject into the staged ones, then `Private` fails. -/
theorem not_private_of_count (hAC : ∀ x, A x → C x) (η : Clause Symbol)
    (h : ¬ ∃ f : {κ : Execution (direct Ψ' Ψ) C .closed //
          Clause.Variant (Execution.resolvent _ C .closed κ) η} →
        {κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed //
          Clause.Variant (Execution.resolvent _ C .closed κ) η},
      Function.Injective f) :
    ¬ Private Ψ' A :=
  fun hpriv => h (exists_injective_with_closed hAC hpriv η)

/-- **Proposition 4.10, item 3, closure.** If the staged classes with a given resolvent do not
inject into the direct ones, then (Rig^exact) fails at the representative of one of them. -/
theorem count_failure_closed (hAC : ∀ x, A x → C x) (η : Clause Symbol)
    (h : ¬ ∃ f : {κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed //
          Clause.Variant (Execution.resolvent _ C .closed κ) η} →
        {κ : Execution (direct Ψ' Ψ) C .closed //
          Clause.Variant (Execution.resolvent _ C .closed κ) η},
      Function.Injective f) :
    ∃ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .closed)) C .closed,
      Clause.Variant (Execution.resolvent _ C .closed κ) η ∧
        ¬ RigidAt Ψ (Execution.rep Ψ A .closed) (Execution.rep _ C .closed κ) :=
  Classical.byContradiction fun hne => h (exists_injective_expand_closed hAC η
    fun κ hκ => Classical.byContradiction fun hr => hne ⟨κ, hκ, hr⟩)

end Closure

/-! ### Structural maximality -/

section Maximality

variable [DecidableEq Symbol] {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
  {A : Symbol → Prop}

/-- **Proposition 4.10, item 2, structural maximality: the fibre.** Under (L1) and (L2); (Sep) is
not needed. -/
theorem expandMaximal_eq_iff (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    {ε : Interaction (ι' ⊕ Execution Ψ A .maximal)}
    (hε : ε.Accepted (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal)
    (κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal) :
    expandMaximal hL1 hL2 κ = expandMaximal hL1 hL2 (Execution.mk _ A .maximal ε hε) ↔
      ∃ α : Nat → ∀ k, Iso (Execution.rep Ψ A .maximal k) (Execution.rep Ψ A .maximal k),
        κ = Execution.mk _ A .maximal (reattach Ψ (Execution.rep Ψ A .maximal) ε α)
          (accepted_reattach (fun k => (Execution.rep_accepted Ψ A .maximal k).solvable) hε α) :=
  expandClass_eq_iff _ _
    (ExposedPieces.of_accepted (by intro h; cases h) (Execution.rep_accepted Ψ A .maximal))
    (fun k => (Execution.rep_accepted Ψ A .maximal k).solvable) (fun _ h => h)
    (fun _ _ => eq_of_isomorphic_rep) hε κ

/-- **Proposition 4.10, item 2, structural maximality: the fibre is finite.** -/
theorem exists_list_of_expandMaximal_eq (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    {ε : Interaction (ι' ⊕ Execution Ψ A .maximal)}
    (hε : ε.Accepted (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal) :
    ∃ L : List (Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal), ∀ κ,
      expandMaximal hL1 hL2 κ = expandMaximal hL1 hL2 (Execution.mk _ A .maximal ε hε) →
        κ ∈ L :=
  exists_list_of_expandClass_eq _ _
    (ExposedPieces.of_accepted (by intro h; cases h) (Execution.rep_accepted Ψ A .maximal))
    (fun k => (Execution.rep_accepted Ψ A .maximal k).solvable) (fun _ h => h)
    (fun _ _ => eq_of_isomorphic_rep) hε

/-- **Proposition 4.10, item 2, structural maximality: injectivity at `ε`.** Expansion on
classes is injective at the class of `ε` exactly when (Rig^exact) holds at `ε`. -/
theorem expandMaximal_injectiveAt_iff (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    {ε : Interaction (ι' ⊕ Execution Ψ A .maximal)}
    (hε : ε.Accepted (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal) :
    (∀ κ, expandMaximal hL1 hL2 κ = expandMaximal hL1 hL2 (Execution.mk _ A .maximal ε hε) →
      κ = Execution.mk _ A .maximal ε hε) ↔ RigidAt Ψ (Execution.rep Ψ A .maximal) ε :=
  expandClass_injectiveAt_iff _ _
    (ExposedPieces.of_accepted (by intro h; cases h) (Execution.rep_accepted Ψ A .maximal))
    (fun k => (Execution.rep_accepted Ψ A .maximal k).solvable) (fun _ h => h)
    (fun _ _ => eq_of_isomorphic_rep) hε

/-- **Proposition 4.10, item 1, structural maximality: the map.** Under (Sep), a chosen
contraction of the representative of each class; (L1) and (L2) are not needed. -/
noncomputable def contractMaximal (hsep : Separated Ψ' Ψ A) :
    Execution (direct Ψ' Ψ) A .maximal →
      Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal :=
  contractRep (fun κ => (Execution.rep_accepted Ψ A .maximal κ).admissible)
    (fun κ => (Execution.rep_accepted Ψ A .maximal κ).solvable)
    fun _ hδ => Contraction.nonempty hδ.admissible.nonempty
      (exists_class_of_blocks fun _ hs =>
        ⟨admissible_blockOf hδ.admissible hs, solvable_blockOf hδ.solvable hs,
          complete_blockOf_maximal (fun _ h => h) hsep hδ.admissible hδ.complete hs⟩)

/-- **Proposition 4.10, item 1, structural maximality.** The map keeps resolvents up to
variants. -/
theorem resolvent_contractMaximal (hsep : Separated Ψ' Ψ A)
    (κ : Execution (direct Ψ' Ψ) A .maximal) :
    Clause.Variant (Execution.resolvent _ A .maximal (contractMaximal hsep κ))
      (Execution.resolvent _ A .maximal κ) :=
  resolvent_contractRep _ _ _ κ

/-- **Proposition 4.10, item 1, structural maximality.** The map is one-to-one. -/
theorem contractMaximal_injective (hsep : Separated Ψ' Ψ A) :
    Function.Injective (contractMaximal hsep) :=
  contractRep_injective _ _ _

/-- Expansion inverts the map, under (L1) and (L2). -/
theorem expandMaximal_contractMaximal (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (κ : Execution (direct Ψ' Ψ) A .maximal) :
    expandMaximal hL1 hL2 (contractMaximal hsep κ) = κ :=
  expandClass_contractRep _ _ _ _ κ

/-- **Proposition 4.10, item 1, structural maximality, by resolvent.** Under (Sep), the classes
of the direct execution with a given resolvent up to variants inject into those of the staged
execution. -/
theorem exists_injective_contract_maximal (hsep : Separated Ψ' Ψ A) (η : Clause Symbol) :
    ∃ f : {κ : Execution (direct Ψ' Ψ) A .maximal //
          Clause.Variant (Execution.resolvent _ A .maximal κ) η} →
        {κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal //
          Clause.Variant (Execution.resolvent _ A .maximal κ) η},
      Function.Injective f := by
  obtain ⟨f, hf, -⟩ := Readings.exists_injective_with
    (F := Execution.resolvent (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal)
    (F' := Execution.resolvent (direct Ψ' Ψ) A .maximal) (contractMaximal hsep)
    (contractMaximal_injective hsep) (resolvent_contractMaximal hsep) η
  exact ⟨f, hf⟩

/-- **Proposition 4.10, item 1, structural maximality, in counts.** Under (Sep), if exactly `n`
direct classes and exactly `m` staged classes have a resolvent that is a variant of `η`, then
`n ≤ m`. -/
theorem exactlyWith_le_separated (hsep : Separated Ψ' Ψ A) {η : Clause Symbol} {n m : Nat}
    (hU : Execution.ExactlyWith (direct Ψ' Ψ) A .maximal η n)
    (hS : Execution.ExactlyWith (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal η m) :
    n ≤ m :=
  Readings.ExactlyWith.le_of_injective (contractMaximal hsep) (contractMaximal_injective hsep)
    (resolvent_contractMaximal hsep) hU hS

/-- **Proposition 4.10, item 2, structural maximality, by resolvent.** Under (L1) and (L2), when
(Rig^exact) holds at the representative of every staged class with a given resolvent up to
variants, those classes inject into the classes of the direct execution with that
resolvent. -/
theorem exists_injective_expand_maximal (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) (η : Clause Symbol)
    (hrig : ∀ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal,
      Clause.Variant (Execution.resolvent _ A .maximal κ) η →
        RigidAt Ψ (Execution.rep Ψ A .maximal) (Execution.rep _ A .maximal κ)) :
    ∃ f : {κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal //
          Clause.Variant (Execution.resolvent _ A .maximal κ) η} →
        {κ : Execution (direct Ψ' Ψ) A .maximal //
          Clause.Variant (Execution.resolvent _ A .maximal κ) η},
      Function.Injective f := by
  refine ⟨fun κ => ⟨expandMaximal hL1 hL2 κ.1,
    (resolvent_expandMaximal hL1 hL2 κ.1).trans κ.2⟩, ?_⟩
  intro κ₁ κ₂ h
  apply Subtype.ext
  have hq : expandMaximal hL1 hL2 κ₁.1 = expandMaximal hL1 hL2 κ₂.1 := congrArg Subtype.val h
  have hmk := Execution.mk_out _ A .maximal κ₂.1
  have hat := (expandMaximal_injectiveAt_iff hL1 hL2
    (Execution.rep_accepted _ A .maximal κ₂.1)).2 (hrig κ₂.1 κ₂.2)
  have := hat κ₁.1 (hq.trans (congrArg (expandMaximal hL1 hL2) hmk.symm))
  exact this.trans hmk

/-- **Proposition 4.10, item 2, structural maximality, in counts.** Under (L1) and (L2), when
(Rig^exact) holds at the representative of every staged class whose resolvent is a variant of
`η`, if exactly `m` staged classes and exactly `n` direct classes have such a resolvent, then
`m ≤ n`. -/
theorem exactlyWith_le_expand_maximal (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A) {η : Clause Symbol}
    (hrig : ∀ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal,
      Clause.Variant (Execution.resolvent _ A .maximal κ) η →
        RigidAt Ψ (Execution.rep Ψ A .maximal) (Execution.rep _ A .maximal κ)) {n m : Nat}
    (hS : Execution.ExactlyWith (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal η m)
    (hU : Execution.ExactlyWith (direct Ψ' Ψ) A .maximal η n) : m ≤ n := by
  obtain ⟨f, hf⟩ := exists_injective_expand_maximal hL1 hL2 η hrig
  exact Readings.ExactlyWith.le_of_injective_with f hf hS hU

/-- **Proposition 4.10, item 3, structural maximality.** If the classes of the direct execution
with a given resolvent do not inject into the staged ones, then (Sep) fails. -/
theorem not_separated_of_count (η : Clause Symbol)
    (h : ¬ ∃ f : {κ : Execution (direct Ψ' Ψ) A .maximal //
          Clause.Variant (Execution.resolvent _ A .maximal κ) η} →
        {κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal //
          Clause.Variant (Execution.resolvent _ A .maximal κ) η},
      Function.Injective f) :
    ¬ Separated Ψ' Ψ A :=
  fun hsep => h (exists_injective_contract_maximal hsep η)

/-- **Proposition 4.10, item 3, structural maximality.** If the staged classes with a given
resolvent do not inject into the direct ones, then (L1) or (L2) fails, or (Rig^exact) fails at
the representative of one of them. -/
theorem count_failure_maximal (η : Clause Symbol)
    (h : ¬ ∃ f : {κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal //
          Clause.Variant (Execution.resolvent _ A .maximal κ) η} →
        {κ : Execution (direct Ψ' Ψ) A .maximal //
          Clause.Variant (Execution.resolvent _ A .maximal κ) η},
      Function.Injective f) :
    ¬ KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A ∨
      ¬ FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A ∨
        ∃ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ A .maximal)) A .maximal,
          Clause.Variant (Execution.resolvent _ A .maximal κ) η ∧
            ¬ RigidAt Ψ (Execution.rep Ψ A .maximal) (Execution.rep _ A .maximal κ) := by
  by_cases hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A
  · by_cases hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A
    · refine Or.inr (Or.inr (Classical.byContradiction fun hne => h ?_))
      exact exists_injective_expand_maximal hL1 hL2 η
        fun κ hκ => Classical.byContradiction fun hr => hne ⟨κ, hκ, hr⟩
    · exact Or.inr (Or.inl hL2)
  · exact Or.inl hL1

end Maximality

end Staging

end TranscendentalSyntax
