import TranscendentalSyntax.Staging.Fibres
import TranscendentalSyntax.Staging.Labelled.Algebra
import TranscendentalSyntax.Staging.Labelled.PreExecution
import TranscendentalSyntax.Staging.Labelled.Rigidity

/-!
# Hiding adequacy on counts

This module proves items 2 and 3 of the paper's Theorem `thm:HA` (hiding adequacy, F46) on
counts, and their consequences: the counts of Proposition `prop:H` (F50) and the congruence of
`≡N` for hiding (Theorem `thm:algebra`, item (ii), F47). Fix a programme `X`, selections
`A ⊆ B` and a context `W`. The map `q` of hiding adequacy (`Programme.expansionClass`) is
the expansion of the staging whose pieces are the fixed representatives of the classes of `X`
for `A` (`Staging/Labelled/Adequacy.lean`), so the fibres of expansion
(`Staging/Fibres.lean`) apply to it once two facts about the pieces are proved.

* **The pieces.** The representatives are exposed (`Programme.exposedPieces_rep`): an
  unlinked occurrence with a symbol of `A` has no partner among the values of `X`, since its
  label would be complementary to the label of the partner, so required by the representation
  invariant, and the representative is complete. Distinct classes have representatives that are
  not isomorphic (`Programme.eq_of_isomorphic_rep`).
* **Reattachments.** A reattachment of an accepted interaction over `W ⊎ Hide_A(X)` is accepted
  (`Programme.accepted_reattach_hide`). Admissibility and solvability are those of the
  staged programme (`Staging.admissible_reattach`, `Staging.solvable_reattach`). A reattachment
  keeps the label at each occurrence (`Programme.item_labels_reattachOccurrence`): a
  self-isomorphism of a representative carries each unlinked occurrence to one with the same
  label, so completeness relative to the requirement is kept.
* **Item 2, the fibres.** The classes with the same image under `q` as the class of `ε` are the
  classes of the reattachments of `ε` (`Programme.expansionClass_eq_iff`), and there are
  finitely many (`Programme.exists_list_of_expansionClass_eq`). So `q` is injective at `ε`
  exactly when every reattachment of `ε` is isomorphic to `ε`
  (`Programme.expansionClass_injectiveAt_iff`, with `Staging.RigidAt`), and injective when
  this holds at every accepted interaction (`Programme.expansionClass_injective_of_rigidAt`).
  None of these needs `W` to avoid `A`.
* **Item 2, counts.** If the two executions have the same counts, then `q` is injective on the
  classes whose resolvent is a variant of `η`, for every clause `η` that finitely many classes
  of `W ⊎ X` have up to variants (`Programme.injectiveOn_of_countsAgree`): `q` maps them
  onto the classes of `W ⊎ X` with that resolvent, a set with as many elements. Conversely, if
  `q` is injective on the classes of each resolvent, the executions have the same counts
  (`Programme.countsAgree_of_injectiveOn`).
* **Item 3, sufficiency.** When no symbol of `A` occurs in `W`, `Rig_pub(A, B)` gives exact
  rigidity at every accepted interaction (`Programme.rigidAt_of_rigidPub`), so `q` is
  injective (`Programme.expansionClass_injective_of_rigidPub`), and the two executions have
  the same counts (`Programme.hiding_sameCounts_of_rigidPub`,
  `Programme.hiding_countsAgree_of_rigidPub`). This is the case when every class of `X`
  for `A` is a tree, in particular when there are finitely many
  (`Programme.expansionClass_injective_of_isTree`,
  `Programme.expansionClass_injective_of_finiteClasses`). With every symbol selected,
  `Rig_pub(A, B)` for every `B` makes `Hide_A(X)` and `X` `≡N` for `A`
  (`Programme.hide_contextEquivN`).
* **Proposition `prop:H`, counts.** When no literal of `Φ'` has a symbol in `B`, under
  `Rig_pub(B, A ∪ B)` for `ι(Φ)`, the executions of `ι(Φ') ⊎ Hide_B(ι(Φ))` and `Φ' ⊎ Φ` on
  `A ∪ B` have the same counts (`Programme.hide_embed_sameCounts_of_rigidPub`), and for
  each clause `η` the classes with a resolvent that is a variant of `η` are in bijection
  (`Programme.hide_embed_bijective_withResolvent`).
* **Congruence of `≡N` for hiding.** If `X ≡N Y` for `P`, and `X` and `Y` both satisfy
  `Rig_pub(A, C)` with `C` all symbols, then `Hide_A(X) ≡N Hide_A(Y)` for `P ∪ A`
  (`Programme.ContextEquivN.hide`; for one symbol, `Programme.ContextEquivN.hide_symbol`).

Sources: the paper's Theorem `thm:HA` (F46), items 2 and 3, with its proof's paragraphs
*Fibres* ("A reattachment `δ'^α` is a correct saturated diagram with the same residual: `α_v`
preserves positions, hence labels ... Conversely, an isomorphism `ψ : exp(δ'_1) → exp(δ'_2)` ...
induces an isomorphism from `δ'^α_1` to `δ'_2`") and *Rigidity* (sufficiency); its Proposition
`prop:H` (F50), "`≡N` holds under `Rig_pub(B, A ∪ B)`"; and its Theorem `thm:algebra`, item (ii)
(F47): "the same holds for `≡N` when `X` and `Y` both satisfy `Rig_P({c}, C)`, where `C` is the
set of all colours". The descent of isomorphisms of expansions to reattachments is
`Staging.isomorphic_reattach_pieceRestrictions` (the paper's Proposition `prop:split`, item 2);
the paper gets finiteness from "A finite diagram has finitely many automorphisms", and here
the reattachments are counted by the positions they move link ends to, as in
`Staging.exists_list_of_expandClass_eq`. The paper writes `Hide_A(X) ⊎ W` and `X ⊎ W`; the
context comes first here.

The direction of item 2 from injectivity over only the clauses with finitely many classes of
`W ⊎ X` to the same counts needs, for the other clauses, a surjection with finite fibres onto an
infinite set to have a domain of the same size; it is in the Mathlib package
(`Contraction.countsAgree_iff_injective`, in `Lists/Execution/Weighted/Counts.lean` there). The
necessity of `Rig_pub(A, B)` in item 3, which uses a probe context, is `Programme.rigidPub_iff`
(`Staging/Labelled/Probe.lean`). Not proved here: the paper's Remark `rem:rig-not-necessary`.
-/

namespace TranscendentalSyntax

universe u v

namespace Programme

open Staging

variable {Symbol : Type v} [DecidableEq Symbol] {ι κ : Type u} {X : Programme ι Symbol}
  {A : Symbol → Prop}

/-! ## The pieces of hiding -/

omit [DecidableEq Symbol] in
/-- Distinct classes have representatives that are not isomorphic. -/
theorem eq_of_isomorphic_rep (c c' : ProgrammeExecution X A)
    (h : Interaction.Isomorphic (ProgrammeExecution.rep X A c) (ProgrammeExecution.rep X A c')) :
    c = c' := by
  rw [← ProgrammeExecution.mk_rep X A c, ← ProgrammeExecution.mk_rep X A c']
  exact (ProgrammeExecution.mk_eq_mk X A).mpr h

omit [DecidableEq Symbol] in
/-- **The representatives are exposed pieces.** An unlinked occurrence of a representative
with a symbol of `A` has no partner among the values of `X`: its label would be complementary
to the label of the partner, so required by the representation invariant, and the
representative is complete. -/
theorem exposedPieces_rep : ExposedPieces X.values (ProgrammeExecution.rep X A) A where
  admissible c := (ProgrammeExecution.rep_accepted X A c).admissible
  no_partner c u r hu hr hA := by
    rintro ⟨i, k, b, hb, hrb⟩
    obtain ⟨r₀, σ, hr₀, rfl⟩ := literal_labels_of_values hr
    have hb' : ((X.clauses i)[k]?).map LabelledItem.value = some (Item.literal b) := by
      rw [← List.getElem?_map]
      exact hb
    obtain ⟨l, hl, hlv⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨b₀, τ, hlb, rfl⟩ := LabelledItem.label_of_value hlv
    have hob : X.IsLabel b₀ := by
      refine ⟨i, ?_⟩
      show Item.literal b₀ ∈ (X.clauses i).map LabelledItem.label
      rw [← hlb]
      exact List.mem_map.mpr ⟨l, List.mem_of_getElem? hl, rfl⟩
    exact (Interaction.mem_unlinked.mp hu).2
      ((ProgrammeExecution.rep_accepted X A c).complete u r₀ hr₀
        ⟨hA, requirement_of_isLabel hob (Literal.Complementary.of_subst hrb)⟩)

/-! ## Reattachments of interactions over `W ⊎ Hide_A(X)` -/

variable {W : Programme κ Symbol} {B : Symbol → Prop}

/-- **A reattachment keeps labels.** At an instance of a class, position `p` of the residual
holds the label of the `p`-th unlinked occurrence of the representative, and the position a
self-isomorphism moves it to holds the label of the image of that occurrence, which is the
same. -/
theorem item_labels_reattachOccurrence (ε : Interaction (κ ⊕ ProgrammeExecution X A))
    (α : Nat → ∀ c, Interaction.Iso (ProgrammeExecution.rep X A c) (ProgrammeExecution.rep X A c))
    (o : Occurrence) :
    ε.item (W.union (X.hide A)).labels
        (reattachOccurrence X.values (ProgrammeExecution.rep X A) ε α o) =
      ε.item (W.union (X.hide A)).labels o := by
  obtain ⟨n, p⟩ := o
  cases hs : ε.instances[n]? with
  | none => rw [reattachOccurrence_none hs]
  | some s =>
      cases s with
      | inl j => rw [reattachOccurrence_inl hs]
      | inr c =>
          rw [reattachOccurrence_inr hs, Interaction.item_eq_bind, Interaction.item_eq_bind]
          simp only [hs, Option.bind_some]
          show (X.residualWith (ProgrammeExecution.rep X A c) _).labels[_]? =
            (X.residualWith (ProgrammeExecution.rep X A c) _).labels[p]?
          rw [getElem?_labels_residualWith, getElem?_labels_residualWith]
          cases hu : ((ProgrammeExecution.rep X A c).unlinked X.values)[p]? with
          | none => rw [movePosition_of_none (α n c) hu, hu]
          | some u =>
              rw [getElem?_movePosition (α n c) hu, Option.bind_some, Option.bind_some]
              exact (α n c).item_relabel X.labels
                (Interaction.inst_lt_of_mem_unlinked (List.mem_of_getElem? hu))

/-- **Reattachments are accepted.** A reattachment of an accepted interaction over
`W ⊎ Hide_A(X)` is accepted: admissible and solvable as over the staged programme, and complete
because it keeps labels, so each unlinked occurrence of the reattachment is the image of an
unlinked occurrence of the interaction with the same label. -/
theorem accepted_reattach_hide {ε : Interaction (κ ⊕ ProgrammeExecution X A)}
    (hε : (W.union (X.hide A)).Accepted B ε)
    (α : Nat → ∀ c, Interaction.Iso (ProgrammeExecution.rep X A c) (ProgrammeExecution.rep X A c)) :
    (W.union (X.hide A)).Accepted B (reattach X.values (ProgrammeExecution.rep X A) ε α) := by
  have hsol : ∀ c, (ProgrammeExecution.rep X A c).Solvable X.values :=
    fun c => (ProgrammeExecution.rep_accepted X A c).solvable
  refine ⟨?_, ?_, fun o a ha hl => ?_⟩
  · rw [values_union_hide]
    exact admissible_reattach hsol (admissible_staged hε) α
  · rw [values_union_hide]
    exact solvable_reattach hsol (solvable_staged hε) α
  · have h₀ : ε.literal (W.union (X.hide A)).labels
        (reattachOccurrence X.values (ProgrammeExecution.rep X A) ε (fun n c => (α n c).symm) o) =
          some a := by
      unfold Interaction.literal
      rw [item_labels_reattachOccurrence]
      exact ha
    rw [endpoints_reattach]
    exact List.mem_map.mpr ⟨_, hε.complete _ a h₀ hl, reattachOccurrence_symm' o⟩

/-! ## The fibres of `q` -/

/-- The class of a reattachment has the same image under `q` as the class of the
interaction: the two expansions are isomorphic. -/
theorem expansionClass_reattach (hAB : ∀ s, A s → B s)
    {ε : Interaction (κ ⊕ ProgrammeExecution X A)} (hε : (W.union (X.hide A)).Accepted B ε)
    (α : Nat → ∀ c, Interaction.Iso (ProgrammeExecution.rep X A c) (ProgrammeExecution.rep X A c)) :
    expansionClass X A W B hAB (ProgrammeExecution.mk _ B
        (reattach X.values (ProgrammeExecution.rep X A) ε α) (accepted_reattach_hide hε α)) =
      expansionClass X A W B hAB (ProgrammeExecution.mk _ B ε hε) := by
  rw [expansionClass_mk, expansionClass_mk]
  exact (ProgrammeExecution.mk_eq_mk _ B).mpr
    (isomorphic_expand_reattach (admissible_staged hε)
      (fun c => (ProgrammeExecution.rep_accepted X A c).admissible) α).symm

/-- **The fibres of `q`** (the paper's Theorem `thm:HA`, item 2). The classes with the same
image under `q` as the class of `ε` are the classes of the reattachments of `ε`. -/
theorem expansionClass_eq_iff (hAB : ∀ s, A s → B s)
    {ε : Interaction (κ ⊕ ProgrammeExecution X A)} (hε : (W.union (X.hide A)).Accepted B ε)
    (c : ProgrammeExecution (W.union (X.hide A)) B) :
    expansionClass X A W B hAB c = expansionClass X A W B hAB (ProgrammeExecution.mk _ B ε hε) ↔
      ∃ α : Nat → ∀ c,
          Interaction.Iso (ProgrammeExecution.rep X A c) (ProgrammeExecution.rep X A c),
        c = ProgrammeExecution.mk _ B (reattach X.values (ProgrammeExecution.rep X A) ε α)
          (accepted_reattach_hide hε α) := by
  have hsol : ∀ c, (ProgrammeExecution.rep X A c).Solvable X.values :=
    fun c => (ProgrammeExecution.rep_accepted X A c).solvable
  constructor
  · obtain ⟨ε₂, hε₂, rfl⟩ := ProgrammeExecution.exists_mk _ B c
    intro h
    rw [expansionClass_mk, expansionClass_mk, ProgrammeExecution.mk_eq_mk] at h
    obtain ⟨e⟩ := h.symm
    exact ⟨pieceRestrictions exposedPieces_rep hAB (admissible_staged hε) (admissible_staged hε₂)
        eq_of_isomorphic_rep e,
      (ProgrammeExecution.mk_eq_mk _ B).mpr (isomorphic_reattach_pieceRestrictions
        exposedPieces_rep hsol hAB (admissible_staged hε) (admissible_staged hε₂)
        eq_of_isomorphic_rep e).symm⟩
  · rintro ⟨α, rfl⟩
    exact expansionClass_reattach hAB hε α

/-- **The fibres of `q` are finite** (the paper's Theorem `thm:HA`, item 2): finitely many
classes have the same image under `q` as the class of `ε`. A reattachment moves each link end
to one of finitely many positions at the same instance. -/
theorem exists_list_of_expansionClass_eq (hAB : ∀ s, A s → B s)
    {ε : Interaction (κ ⊕ ProgrammeExecution X A)} (hε : (W.union (X.hide A)).Accepted B ε) :
    ∃ L : List (ProgrammeExecution (W.union (X.hide A)) B), ∀ c,
      expansionClass X A W B hAB c = expansionClass X A W B hAB (ProgrammeExecution.mk _ B ε hε) →
        c ∈ L := by
  classical
  let b : Occurrence → Nat := fun o => o.pos + 1 +
    (ε.instances[o.inst]?).elim 0 (Sum.elim (fun _ => 0)
      fun k => ((ProgrammeExecution.rep X A k).unlinked X.values).length)
  refine ⟨(linkMoves b ε.links).filterMap fun ls =>
    if h : (W.union (X.hide A)).Accepted B ⟨ε.instances, ls⟩ then
      some (ProgrammeExecution.mk _ B _ h) else none, fun c hc => ?_⟩
  obtain ⟨α, rfl⟩ := (expansionClass_eq_iff hAB hε c).mp hc
  have hb : ∀ o, (reattachOccurrence X.values (ProgrammeExecution.rep X A) ε α o).pos < b o := by
    intro o
    obtain ⟨n, p⟩ := o
    cases hs : ε.instances[n]? with
    | none =>
        rw [reattachOccurrence_none hs]
        simp only [b]
        omega
    | some s =>
        cases s with
        | inl j =>
            rw [reattachOccurrence_inl hs]
            simp only [b]
            omega
        | inr k =>
            rw [reattachOccurrence_inr hs]
            have := movePosition_lt (Ψ := X.values) (α n k) p
            simp only [b, hs, Option.elim, Sum.elim_inr]
            omega
  refine List.mem_filterMap.mpr ⟨(reattach X.values (ProgrammeExecution.rep X A) ε α).links,
    map_mem_linkMoves b (reattachOccurrence X.values (ProgrammeExecution.rep X A) ε α)
      (fun o => ⟨reattachOccurrence_inst o, hb o⟩) ε.links, ?_⟩
  have hacc : (W.union (X.hide A)).Accepted B
      ⟨ε.instances, (reattach X.values (ProgrammeExecution.rep X A) ε α).links⟩ :=
    accepted_reattach_hide hε α
  rw [dite_eq_left hacc]
  rfl

/-- **Injectivity at `ε`** (the paper's Theorem `thm:HA`, item 2): `q` is injective at the
class of `ε` exactly when every reattachment of `ε` is isomorphic to `ε` (`Rig^exact`). -/
theorem expansionClass_injectiveAt_iff (hAB : ∀ s, A s → B s)
    {ε : Interaction (κ ⊕ ProgrammeExecution X A)} (hε : (W.union (X.hide A)).Accepted B ε) :
    (∀ c, expansionClass X A W B hAB c =
        expansionClass X A W B hAB (ProgrammeExecution.mk _ B ε hε) →
          c = ProgrammeExecution.mk _ B ε hε) ↔
      RigidAt X.values (ProgrammeExecution.rep X A) ε := by
  constructor
  · intro h α
    exact (ProgrammeExecution.mk_eq_mk _ B).mp (h _ (expansionClass_reattach hAB hε α))
  · intro hrig c hc
    obtain ⟨α, rfl⟩ := (expansionClass_eq_iff hAB hε c).mp hc
    exact (ProgrammeExecution.mk_eq_mk _ B).mpr (hrig α)

/-- `q` is injective when `Rig^exact` holds at every accepted interaction over
`W ⊎ Hide_A(X)`. -/
theorem expansionClass_injective_of_rigidAt (hAB : ∀ s, A s → B s)
    (hrig : ∀ ε : Interaction (κ ⊕ ProgrammeExecution X A), (W.union (X.hide A)).Accepted B ε →
      RigidAt X.values (ProgrammeExecution.rep X A) ε) :
    Function.Injective (expansionClass X A W B hAB) := by
  intro c₁ c₂ h
  obtain ⟨ε, hε, rfl⟩ := ProgrammeExecution.exists_mk _ B c₂
  exact (expansionClass_injectiveAt_iff hAB hε).mpr (hrig ε hε) c₁ h

/-! ## Rigidity -/

/-- **`Rig_pub(A, B)` makes `q` injective** (the paper's Theorem `thm:HA`, item 3,
sufficiency). When no symbol of `A` occurs in `W`, `Rig_pub(A, B)` gives `Rig^exact` at every
accepted interaction (`Programme.rigidAt_of_rigidPub`). -/
theorem expansionClass_injective_of_rigidPub (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (hrig : RigidPub X A B) : Function.Injective (expansionClass X A W B hAB) :=
  expansionClass_injective_of_rigidAt hAB fun _ hε => rigidAt_of_rigidPub hW hrig hε

/-- When every class of `X` for `A` is a tree, `q` is injective (the paper's Theorem `thm:HA`,
item 3). -/
theorem expansionClass_injective_of_isTree (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (h : ∀ c, (ProgrammeExecution.rep X A c).IsTree) :
    Function.Injective (expansionClass X A W B hAB) :=
  expansionClass_injective_of_rigidPub hAB hW (rigidPub_of_isTree h B)

/-- When `X` has finitely many classes for `A`, `q` is injective (the paper's Theorem `thm:HA`,
item 3). -/
theorem expansionClass_injective_of_finiteClasses (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (h : FiniteClasses X A) : Function.Injective (expansionClass X A W B hAB) :=
  expansionClass_injective_of_rigidPub hAB hW (rigidPub_of_finiteClasses h B)

/-- **Counts under `Rig_pub(A, B)`** (the paper's Theorem `thm:HA`, item 3): when no symbol of
`A` occurs in `W`, `Ex_B(W ⊎ Hide_A(X)) ≃_# Ex_B(W ⊎ X)`. -/
theorem hiding_sameCounts_of_rigidPub (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (hrig : RigidPub X A B) :
    Readings.SameCounts (ProgrammeExecution.resolvent (W.union (X.hide A)) B)
      (ProgrammeExecution.resolvent (W.union X) B) :=
  hiding_sameCounts_of_injective hAB hW (expansionClass_injective_of_rigidPub hAB hW hrig)

/-- The counts under `Rig_pub(A, B)`, clause by clause: for every clause `η`, the classes of the
two executions whose resolvent is a variant of `η` are in bijection. -/
theorem hiding_countsAgree_of_rigidPub (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (hrig : RigidPub X A B) : CountsAgree (W.union (X.hide A)) B (W.union X) B :=
  countsAgree_of_sameCounts (hiding_sameCounts_of_rigidPub hAB hW hrig)

/-! ## Counts clause by clause -/

/-- `q` on the classes whose resolvent is a variant of `η`. -/
noncomputable def expansionClassWith (hAB : ∀ s, A s → B s) (η : Clause Symbol) :
    ProgrammeExecution.WithResolvent (W.union (X.hide A)) B η →
      ProgrammeExecution.WithResolvent (W.union X) B η :=
  fun c => ⟨expansionClass X A W B hAB c.1, (resolvent_expansionClass hAB c.1).trans c.2⟩

theorem expansionClassWith_surjective (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (η : Clause Symbol) : Function.Surjective (expansionClassWith (X := X) (W := W) hAB η) := by
  intro d
  obtain ⟨c, hc⟩ := expansionClass_surjective hAB hW d.1
  have hv := resolvent_expansionClass hAB c
  rw [hc] at hv
  exact ⟨⟨c, hv.symm.trans d.2⟩, Subtype.ext hc⟩

/-- A list with the members of a list, each once. -/
private theorem exists_nodup_cover {α : Type _} (L : List α) :
    ∃ L' : List α, L'.Nodup ∧ ∀ a, a ∈ L' ↔ a ∈ L := by
  classical
  induction L with
  | nil => exact ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | cons x L ih =>
      obtain ⟨L', hnd, hmem⟩ := ih
      by_cases hx : x ∈ L'
      · refine ⟨L', hnd, fun a => ⟨fun ha => List.mem_cons_of_mem x ((hmem a).mp ha), ?_⟩⟩
        intro ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hx
        · exact (hmem a).mpr ha
      · refine ⟨x :: L', List.nodup_cons.mpr ⟨hx, hnd⟩, fun a => ?_⟩
        rw [List.mem_cons, List.mem_cons, hmem a]

/-- **Pigeonhole.** If a finite type is in bijection with another, every map of the other onto
it is injective. -/
private theorem injective_of_surjective_of_bijective {α β : Type _} {f g : α → β}
    (hf : Function.Injective f) (hfs : Function.Surjective f) (hg : Function.Surjective g)
    (hfin : ∃ L : List β, ∀ b, b ∈ L) : Function.Injective g := by
  classical
  obtain ⟨L, hL⟩ := hfin
  obtain ⟨Lb, hnd, hmem⟩ := exists_nodup_cover L
  let finv : β → α := fun b => Classical.choose (hfs b)
  have hfinv : ∀ b, f (finv b) = b := fun b => Classical.choose_spec (hfs b)
  let La := Lb.map finv
  have hLa : ∀ a, a ∈ La := fun a => List.mem_map.mpr ⟨f a, (hmem _).mpr (hL _), hf (hfinv _)⟩
  intro a₁ a₂ h
  refine Classical.byContradiction fun hne => ?_
  have hsub : Lb ⊆ (La.erase a₂).map g := by
    intro b _
    obtain ⟨a, rfl⟩ := hg b
    by_cases ha : a = a₂
    · subst ha
      rw [← h]
      exact List.mem_map_of_mem ((List.mem_erase_of_ne hne).mpr (hLa a₁))
    · exact List.mem_map_of_mem ((List.mem_erase_of_ne ha).mpr (hLa a))
  have hlen := hnd.length_le_of_subset hsub
  rw [List.length_map, List.length_erase_of_mem (hLa a₂), List.length_map] at hlen
  have hpos : 0 < Lb.length := List.length_pos_of_mem ((hmem _).mpr (hL (g a₂)))
  omega

/-- **Item 2, counts, the direction from `≃_#`** (the paper's Theorem `thm:HA`, item 2): if the
two executions have the same counts, then `q` is injective on the classes whose resolvent is a
variant of `η`, for every clause `η` that finitely many classes of `W ⊎ X` have. On these
classes `q` is onto the classes of `W ⊎ X` with that resolvent, which are as many. -/
theorem injectiveOn_of_countsAgree (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (h : CountsAgree (W.union (X.hide A)) B (W.union X) B) (η : Clause Symbol)
    (hfin : ∃ L : List (ProgrammeExecution (W.union X) B), ∀ d,
      Clause.Variant (ProgrammeExecution.resolvent (W.union X) B d) η → d ∈ L) :
    Function.Injective (expansionClassWith (X := X) (W := W) hAB η) := by
  classical
  obtain ⟨f, hf, hfs⟩ := h η
  obtain ⟨L, hL⟩ := hfin
  refine injective_of_surjective_of_bijective hf hfs (expansionClassWith_surjective hAB hW η)
    ⟨L.filterMap fun d => if hd : Clause.Variant (ProgrammeExecution.resolvent _ B d) η then
      some ⟨d, hd⟩ else none, fun d => List.mem_filterMap.mpr ⟨d.1, hL d.1 d.2, ?_⟩⟩
  rw [dite_eq_left d.2]
  rfl

/-- **Item 2, counts, from injectivity on each resolvent**: if `q` is injective on the classes
whose resolvent is a variant of `η`, for every clause `η`, the two executions have the same
counts. -/
theorem countsAgree_of_injectiveOn (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (h : ∀ η, Function.Injective (expansionClassWith (X := X) (W := W) hAB η)) :
    CountsAgree (W.union (X.hide A)) B (W.union X) B :=
  fun η => ⟨expansionClassWith hAB η, h η, expansionClassWith_surjective hAB hW η⟩

end Programme

/-! ## Proposition `prop:H` on counts, and the congruence of `≡N` for hiding -/

namespace Programme

variable {Symbol : Type v} [DecidableEq Symbol] {ι ι' κ : Type u}

/-- **Proposition `prop:H`, counts.** When no literal of `Φ'` has a symbol in `B`, under
`Rig_pub(B, A ∪ B)` for `ι(Φ)`, `Ex_{A∪B}(ι(Φ') ⊎ Hide_B(ι(Φ))) ≃_# Ex_{A∪B}(Φ' ⊎ Φ)`, the
latter with structural maximality. -/
theorem hide_embed_sameCounts_of_rigidPub (Φ' : κ → Clause Symbol) (Φ : ι → Clause Symbol)
    (A B : Symbol → Prop) (h : ∀ k a, Item.literal a ∈ Φ' k → ¬ B a.symbol)
    (hrig : RigidPub (embed Φ) B fun s => A s ∨ B s) :
    Readings.SameCounts
      (ProgrammeExecution.resolvent ((embed Φ').union ((embed Φ).hide B)) fun s => A s ∨ B s)
      (Execution.resolvent (Sum.elim Φ' Φ) (fun s => A s ∨ B s) .maximal) :=
  hide_embed_sameCounts_of_injective Φ' Φ A B h
    (expansionClass_injective_of_rigidPub _ (avoids_embed h) hrig)

/-- **Proposition `prop:H`, counts, clause by clause**: under the hypotheses of
`Programme.hide_embed_sameCounts_of_rigidPub`, for every clause `η`, the classes of the
two executions whose resolvent is a variant of `η` are in bijection. -/
theorem hide_embed_bijective_withResolvent (Φ' : κ → Clause Symbol) (Φ : ι → Clause Symbol)
    (A B : Symbol → Prop) (h : ∀ k a, Item.literal a ∈ Φ' k → ¬ B a.symbol)
    (hrig : RigidPub (embed Φ) B fun s => A s ∨ B s) (η : Clause Symbol) :
    ∃ f : ProgrammeExecution.WithResolvent ((embed Φ').union ((embed Φ).hide B))
          (fun s => A s ∨ B s) η →
        {κ : Execution (Sum.elim Φ' Φ) (fun s => A s ∨ B s) .maximal //
          Clause.Variant (Execution.resolvent (Sum.elim Φ' Φ) (fun s => A s ∨ B s) .maximal κ) η},
      Function.Injective f ∧ Function.Surjective f := by
  obtain ⟨m⟩ := hide_embed_sameCounts_of_rigidPub Φ' Φ A B h hrig
  refine ⟨fun c => ⟨m.toFun c.1, (m.variant c.1).symm.trans c.2⟩,
    fun c c' hcc => Subtype.ext (m.toFun_injective (congrArg Subtype.val hcc)), fun d => ?_⟩
  refine ⟨⟨m.invFun d.1, ?_⟩, Subtype.ext (m.right_inv d.1)⟩
  have hv := m.variant (m.invFun d.1)
  rw [m.right_inv d.1] at hv
  exact hv.trans d.2

/-- **`Rig_pub(A, C)` gives `≡N`** (the paper's Theorem `thm:HA`, item 3): when `X` satisfies
`Rig_pub(A, C)` with `C` all symbols, `Hide_A(X) ≡N X` for `A`: against every context with no
symbol of `A`, with every symbol selected, the two executions have the same counts. -/
theorem hide_contextEquivN (X : Programme ι Symbol) (A : Symbol → Prop)
    (hrig : RigidPub X A fun _ => True) : ContextEquivN A (X.hide A) X :=
  fun _ _ hW => hiding_countsAgree_of_rigidPub (fun _ _ => trivial) hW hrig

/-- **Congruence of `≡N` for hiding** (the paper's Theorem `thm:algebra`, item (ii), F47). If
`X ≡N Y` for the private symbols `P`, and `X` and `Y` both satisfy `Rig_pub(A, C)` with `C` all
symbols, then `Hide_A(X) ≡N Hide_A(Y)` for `P ∪ A`. Against a context `W` with no symbol of
`P ∪ A`, the execution of `W ⊎ Hide_A(X)` has the counts of `W ⊎ X` by hiding adequacy under
rigidity, which has those of `W ⊎ Y` by hypothesis, which has those of `W ⊎ Hide_A(Y)`. -/
theorem ContextEquivN.hide {P : Symbol → Prop} {X : Programme ι Symbol}
    {Y : Programme ι' Symbol} (h : ContextEquivN P X Y) (A : Symbol → Prop)
    (hX : RigidPub X A fun _ => True) (hY : RigidPub Y A fun _ => True) :
    ContextEquivN (fun s => P s ∨ A s) (X.hide A) (Y.hide A) := by
  intro κ W hW
  have hWA : W.Avoids A := hW.mono fun _ hs => Or.inr hs
  have hWP : W.Avoids P := hW.mono fun _ hs => Or.inl hs
  exact (hiding_countsAgree_of_rigidPub (fun _ _ => trivial) hWA hX).trans
    ((h κ W hWP).trans (hiding_countsAgree_of_rigidPub (fun _ _ => trivial) hWA hY).symm)

/-- The congruence of `≡N` for hiding one symbol `c`, as the paper states it: if `X ≡N Y` for
`P`, and `X` and `Y` both satisfy `Rig_pub({c}, C)` with `C` all symbols, then
`Hide_c(X) ≡N Hide_c(Y)` for `P ∪ {c}`. -/
theorem ContextEquivN.hide_symbol {P : Symbol → Prop} {X : Programme ι Symbol}
    {Y : Programme ι' Symbol} (h : ContextEquivN P X Y) (c : Symbol)
    (hX : RigidPub X (· = c) fun _ => True) (hY : RigidPub Y (· = c) fun _ => True) :
    ContextEquivN (fun s => P s ∨ s = c) (X.hide (· = c)) (Y.hide (· = c)) :=
  h.hide (· = c) hX hY

end Programme

end TranscendentalSyntax
