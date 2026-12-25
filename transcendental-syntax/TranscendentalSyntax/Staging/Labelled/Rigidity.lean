import TranscendentalSyntax.Staging.Labelled.Adequacy
import TranscendentalSyntax.Staging.Conditions
import TranscendentalSyntax.Execution.Covers
import TranscendentalSyntax.Execution.Rigidity

/-!
# Hiding adequacy: rigidity

This module proves the part of item 3 of the paper's Theorem `thm:HA` (hiding adequacy, F46)
that concerns the hidden classes: the condition `Rig_pub(A, B)` makes every reattachment of an
accepted interaction over `W ⊎ Hide_A(X)` equal to the interaction, and it holds when every
class of `X` for `A` is a tree, in particular when there are finitely many classes.

* **`Rig_pub(A, B)`** (`Programme.RigidPub`): every self-isomorphism of the representative
  of every class of `X` for `A` fixes each of its unlinked occurrences whose label has a symbol
  of `B` and none of `A`. An isomorphism keeps positions, so fixing an occurrence is fixing its
  instance.
* **Links at residuals** (`Programme.exists_port_of_mem_endpoints`). When no symbol of `A`
  occurs in `W`, a link end at an instance of a class `c` in an accepted interaction over
  `W ⊎ Hide_A(X)` is at the place of an unlinked occurrence of the representative of `c` whose
  label has a symbol of `B` and none of `A`. Its symbol is in `B` because the interaction is
  admissible on `B`. A symbol of `A` would make the label complementary to the label at the
  other end of the link, so required by `W ⊎ X`, by the representation invariant, and so by `X`,
  since `W` is free of `A`; the representative, complete, would then link the occurrence.
* **Exact rigidity** (`Programme.rigidAt_of_rigidPub`). Under `Rig_pub(A, B)`, every
  accepted interaction over `W ⊎ Hide_A(X)` satisfies `Staging.RigidAt` for the staging with the
  representatives as pieces: a reattachment moves only link ends, which sit at occurrences the
  self-isomorphisms fix, so it is the interaction itself.
* **Trees** (`Programme.rigidPub_of_isTree`). When the representative of every class is a
  tree, `Rig_pub(A, B)` holds for every `B`, since a tree has no self-isomorphism other than the
  identity (`Interaction.Iso.toFun_eq_self_of_isTree`).
* **Finitely many classes** (`Programme.rigidPub_of_finiteClasses`). Covers of an accepted
  interaction along a link that is not a bridge are accepted (`Programme.Accepted.cover`),
  for completeness relative to the requirement as for every completion, and covers of different
  degrees are not isomorphic. So finitely many classes make every accepted interaction a tree
  (`Programme.isTree_of_finiteClasses`).

Sources: the paper's Definition `def:rigidity` (`Rig_pub(A, B)`; `Rig^exact`, which is
`Staging.RigidAt` with the representatives of the classes as pieces) and Theorem `thm:HA`,
item 3, with its proof's paragraph *Rigidity*: "At a residual vertex of δ', only ports with a
colour in B \ A can carry an edge ... If every α_v fixes these ports, then δ'^α = δ', which gives
sufficiency", and "a tree has only the identity automorphism, by the proof of Lemma
`lem:rigidity` read on labels, and finitely many classes are trees, by the covering argument of
Fact `fact:F3` read on labelled diagrams". The paper reads the colour of a port on its ray;
here it is the symbol of the label, which is the symbol of the value, since each value is an
instance of its label. The covers and the rigidity of trees are those of
`Execution/Covers.lean` and `Execution/Rigidity.lean`; only completeness relative to the
requirement is proved here for covers.

That exact rigidity makes the map `q` of hiding adequacy injective (item 2 of the theorem, its
fibres), hence that `q` is injective under `Rig_pub(A, B)`, is proved in
`Staging/Labelled/Fibres.lean`. The necessity of `Rig_pub(A, B)` in item 3, with plain probe
contexts, is proved in `Staging/Labelled/Probe.lean` (`Programme.rigidPub_iff`).
-/

namespace TranscendentalSyntax

universe u v

namespace Programme

open Staging

variable {Symbol : Type v} {ι κ : Type u}

section Definitions

variable (X : Programme ι Symbol) (A : Symbol → Prop)

/-- **`Rig_pub(A, B)`** (the paper's Definition `def:rigidity`): every self-isomorphism of the
representative of every class of `X` for `A` fixes each of its unlinked occurrences whose label
has a symbol of `B` and none of `A`. -/
def RigidPub (B : Symbol → Prop) : Prop :=
  ∀ (c : ProgrammeExecution X A)
    (e : Interaction.Iso (ProgrammeExecution.rep X A c) (ProgrammeExecution.rep X A c))
    (u : Occurrence) (b : Literal Symbol), u ∈ (ProgrammeExecution.rep X A c).unlinked X.values →
    (ProgrammeExecution.rep X A c).literal X.labels u = some b → B b.symbol → ¬ A b.symbol →
    e.toFun u.inst = u.inst

/-- The classes of `X` for `A` are *finitely many*: a list of interactions represents every
class, as `FiniteClasses` says for plain programmes. -/
def FiniteClasses : Prop :=
  ∃ L : List (Interaction ι), ∀ δ, X.Accepted A δ → ∃ δ' ∈ L, Interaction.Isomorphic δ δ'

end Definitions

variable {X : Programme ι Symbol} {A : Symbol → Prop}

/-! ## Links at residuals, and exact rigidity -/

/-- A self-isomorphism that fixes the instance of the unlinked occurrence at place `p` does not
move `p`. -/
private theorem movePosition_of_fixes {Ψ : ι → Clause Symbol} {δ : Interaction ι}
    {e : Interaction.Iso δ δ} {p : Nat} {u : Occurrence} (hu : (δ.unlinked Ψ)[p]? = some u)
    (hfix : e.toFun u.inst = u.inst) : movePosition Ψ e p = p := by
  unfold movePosition
  split
  · rename_i u' hu'
    rw [hu] at hu'
    cases hu'
    obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    have hrel : ((δ.unlinked Ψ)[p]).relabel e.toFun = (δ.unlinked Ψ)[p] := by
      simp only [Occurrence.relabel, hfix]
    rw [hrel]
    exact Interaction.unlinked_nodup.idxOf_getElem p hp
  · rfl

section Residuals

variable [DecidableEq Symbol]

/-- **Links at residuals.** In an accepted interaction over `W ⊎ Hide_A(X)`, when no symbol of
`A` occurs in `W`, a link end at an instance of a class `c` is at the place of an unlinked
occurrence of the representative of `c` whose label has a symbol of `B` and none of `A`. -/
theorem exists_port_of_mem_endpoints {W : Programme κ Symbol} {B : Symbol → Prop}
    (hW : W.Avoids A) {ε : Interaction (κ ⊕ ProgrammeExecution X A)}
    (hε : (W.union (X.hide A)).Accepted B ε) {o : Occurrence} (ho : o ∈ ε.endpoints)
    {c : ProgrammeExecution X A} (hc : ε.instances[o.inst]? = some (.inr c)) :
    ∃ u b, ((ProgrammeExecution.rep X A c).unlinked X.values)[o.pos]? = some u ∧
      (ProgrammeExecution.rep X A c).literal X.labels u = some b ∧ B b.symbol ∧
        ¬ A b.symbol := by
  have hends : ∃ o' a a', ε.literal (W.union (X.hide A)).values o = some a ∧
      ε.literal (W.union (X.hide A)).values o' = some a' ∧ B a.symbol ∧ a.Complementary a' := by
    obtain ⟨l, hl, hol⟩ := Interaction.mem_endpoints.mp ho
    obtain ⟨a, a', ha, ha', hB, haa⟩ := hε.admissible.complementary l hl
    rcases hol with rfl | rfl
    · exact ⟨l.2, a, a', ha, ha', hB, haa⟩
    · exact ⟨l.1, a', a, ha', ha, by rw [← haa.2.1]; exact hB, haa.symm⟩
  obtain ⟨o', a, a', ha, ha', hB, haa⟩ := hends
  obtain ⟨b, σ, hb, rfl⟩ := literal_labels_of_values ha
  obtain ⟨b', σ', hb', rfl⟩ := literal_labels_of_values ha'
  have hbb : b.Complementary b' := Literal.Complementary.of_subst haa
  obtain ⟨u, hu, hub⟩ : ∃ u, ((ProgrammeExecution.rep X A c).unlinked X.values)[o.pos]? = some u ∧
      (ProgrammeExecution.rep X A c).item X.labels u = some (.literal b) := by
    obtain ⟨s, hs, hx⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp hb)
    rw [hc] at hs
    cases hs
    have hl : (X.residualWith (ProgrammeExecution.rep X A c)
        (((ProgrammeExecution.rep X A c).unifier X.values).getD Term.var)).labels[o.pos]? =
        some (.literal b) := hx
    rw [getElem?_labels_residualWith] at hl
    exact Option.bind_eq_some_iff.mp hl
  refine ⟨u, b, hu, Interaction.literal_eq_some.mpr hub, hB, fun hA => ?_⟩
  have hreq : X.requirement b := by
    obtain ⟨s, -, hs⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp hb')
    rcases requirement_of_isLabel (X := W.union (X.hide A)) ⟨s, List.mem_of_getElem? hs⟩ hbb
      with hWb | hXb
    · exact absurd hA (hW b hWb)
    · exact hXb
  exact (Interaction.mem_unlinked.mp (List.mem_of_getElem? hu)).2
    ((ProgrammeExecution.rep_accepted X A c).complete u b (Interaction.literal_eq_some.mpr hub)
      ⟨hA, hreq⟩)

/-- **`Rig_pub(A, B)` gives exact rigidity** (the paper's Theorem `thm:HA`, item 3, the step of
sufficiency on reattachments). When no symbol of `A` occurs in `W`, every reattachment of an
accepted interaction over `W ⊎ Hide_A(X)` is the interaction itself. -/
theorem rigidAt_of_rigidPub {W : Programme κ Symbol} {B : Symbol → Prop} (hW : W.Avoids A)
    (hrig : RigidPub X A B) {ε : Interaction (κ ⊕ ProgrammeExecution X A)}
    (hε : (W.union (X.hide A)).Accepted B ε) :
    RigidAt X.values (ProgrammeExecution.rep X A) ε := by
  intro α
  have hfix : ∀ o ∈ ε.endpoints,
      reattachOccurrence X.values (ProgrammeExecution.rep X A) ε α o = o := by
    intro o ho
    unfold reattachOccurrence
    split
    · rename_i c hc
      obtain ⟨u, b, hu, hb, hB, hA⟩ := exists_port_of_mem_endpoints hW hε ho hc
      rw [movePosition_of_fixes hu
        (hrig c (α o.inst c) u b (List.mem_of_getElem? hu) hb hB hA)]
    · rfl
  have hlinks : ε.links.map (fun l =>
      (reattachOccurrence X.values (ProgrammeExecution.rep X A) ε α l.1,
        reattachOccurrence X.values (ProgrammeExecution.rep X A) ε α l.2)) = ε.links := by
    refine (List.map_congr_left (g := id) fun l hl => ?_).trans (List.map_id ε.links)
    show (_, _) = l
    rw [hfix l.1 (Interaction.mem_endpoints.mpr ⟨l, hl, Or.inl rfl⟩),
      hfix l.2 (Interaction.mem_endpoints.mpr ⟨l, hl, Or.inr rfl⟩)]
  have hre : reattach X.values (ProgrammeExecution.rep X A) ε α = ε := by
    show Interaction.mk ε.instances _ = ε
    rw [hlinks]
  rw [hre]
  exact Interaction.Isomorphic.refl ε

end Residuals

/-! ## Trees and finitely many classes -/

/-- **Trees are rigid** (the paper's Theorem `thm:HA`, item 3): when the representative of every
class of `X` for `A` is a tree, `Rig_pub(A, B)` holds for every `B`. -/
theorem rigidPub_of_isTree (h : ∀ c, (ProgrammeExecution.rep X A c).IsTree) (B : Symbol → Prop) :
    RigidPub X A B := by
  intro c e u b hu _ _ _
  exact Interaction.Iso.toFun_eq_self_of_isTree (ProgrammeExecution.rep_accepted X A c).admissible
    (h c) e u.inst (Interaction.inst_lt_of_mem_unlinked hu)

/-- **Covers keep completeness relative to the requirement**: an occurrence of a cover holds
the label of the corresponding occurrence, whose link has a copy at it. This is the argument of
`Interaction.cover_complete`, with the programme's requirement in place of a completion. -/
theorem complete_cover {δ : Interaction ι} {l₀ : Link} {n : Nat} (hcomp : X.Complete A δ) :
    X.Complete A (δ.cover l₀ n) := by
  rintro ⟨i, p⟩ a ho hlink
  have hlt : i < δ.instances.length * n := by
    have := Interaction.inst_lt_of_literal_eq_some ho
    rwa [Interaction.cover_length] at this
  have hN : 0 < δ.instances.length := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.zero_mul] at hlt
    exact Nat.not_lt_zero _ hlt
  have hqc : i / δ.instances.length < n :=
    (Nat.div_lt_iff_lt_mul hN).2 (by rw [Nat.mul_comm]; exact hlt)
  have hm : i % δ.instances.length < δ.instances.length := Nat.mod_lt _ hN
  have hrel : (⟨i % δ.instances.length, p⟩ : Occurrence).relabel
      (δ.instances.length * (i / δ.instances.length) + ·) = ⟨i, p⟩ := by
    simp only [Occurrence.relabel, Occurrence.mk.injEq, and_true]
    exact Nat.div_add_mod i _
  rw [← hrel, Interaction.literal_cover X.labels δ l₀ hqc hm] at ho
  obtain ⟨l, hl, hol⟩ := Interaction.mem_endpoints.1 (hcomp _ a ho hlink)
  rw [Interaction.mem_endpoints]
  rcases hol with h | h
  · refine ⟨Interaction.coverLink δ.instances.length n l₀ (i / δ.instances.length) l,
      Interaction.mem_cover_links.2 ⟨_, hqc, l, hl, rfl⟩, Or.inl ?_⟩
    simp only [Interaction.coverLink]
    rw [← h, hrel]
  · obtain ⟨c', hc', harr⟩ := Interaction.exists_arrival l₀ l hqc
    refine ⟨Interaction.coverLink δ.instances.length n l₀ c' l,
      Interaction.mem_cover_links.2 ⟨c', hc', l, hl, rfl⟩, Or.inr ?_⟩
    simp only [Interaction.coverLink, harr]
    rw [← h, hrel]

/-- **Covers are accepted**: the cover of degree `n ≥ 1` of an accepted interaction along a link
that is not a bridge is accepted. -/
theorem Accepted.cover {δ : Interaction ι} (h : X.Accepted A δ) {l₀ : Link} {n : Nat}
    (hl₀ : l₀ ∈ δ.links) (hb : ¬ δ.IsBridge l₀) (hn : 0 < n) : X.Accepted A (δ.cover l₀ n) where
  admissible :=
    { nonempty := Interaction.cover_nonempty h.admissible hn
      complementary := Interaction.cover_complementary h.admissible
      disjoint := Interaction.cover_disjoint h.admissible
      connected := Interaction.cover_connected h.admissible hl₀ hb }
  solvable := Interaction.cover_solvable h.admissible h.solvable
  complete := complete_cover h.complete

private theorem le_sum_of_mem {M : List Nat} {x : Nat} (h : x ∈ M) : x ≤ M.sum := by
  induction M with
  | nil => cases h
  | cons y M ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with h | h
    · omega
    · have := ih h
      omega

/-- **Infinitely many classes**: if an accepted interaction has a link that is not a bridge, no
list of interactions represents every class of `X` for `A`. -/
theorem not_finiteClasses_of_not_isBridge {δ : Interaction ι} (h : X.Accepted A δ) {l₀ : Link}
    (hl₀ : l₀ ∈ δ.links) (hb : ¬ δ.IsBridge l₀) : ¬ FiniteClasses X A := by
  rintro ⟨L, hL⟩
  have hN := h.admissible.length_pos
  have hmem : ∀ k, δ.instances.length * (k + 1) ∈ L.map fun δ' => δ'.instances.length := by
    intro k
    obtain ⟨δ', hδ', ⟨e⟩⟩ := hL _ (h.cover hl₀ hb (Nat.succ_pos k))
    rw [← Interaction.cover_length δ l₀, e.instances_length_eq]
    exact List.mem_map.2 ⟨δ', hδ', rfl⟩
  have hle := le_sum_of_mem (hmem (L.map fun δ' => δ'.instances.length).sum)
  have := Nat.le_mul_of_pos_left ((L.map fun δ' => δ'.instances.length).sum + 1) hN
  omega

/-- **With finitely many classes, every accepted interaction is a tree.** -/
theorem isTree_of_finiteClasses (h : FiniteClasses X A) {δ : Interaction ι}
    (hδ : X.Accepted A δ) : δ.IsTree :=
  fun _ hl => Classical.byContradiction fun hb => not_finiteClasses_of_not_isBridge hδ hl hb h

/-- **Finitely many classes give `Rig_pub(A, B)`** for every `B` (the paper's Theorem `thm:HA`,
item 3). -/
theorem rigidPub_of_finiteClasses (h : FiniteClasses X A) (B : Symbol → Prop) :
    RigidPub X A B :=
  rigidPub_of_isTree (fun c => isTree_of_finiteClasses h (ProgrammeExecution.rep_accepted X A c)) B

end Programme

end TranscendentalSyntax
