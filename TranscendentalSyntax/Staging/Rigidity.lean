import TranscendentalSyntax.Staging.Surjection
import TranscendentalSyntax.Execution.Covers
import TranscendentalSyntax.Execution.Rigidity

/-!
# Rigidity from finiteness

The condition (Rig) on a staging (`Rigid`, `Staging/Conditions.lean`) asks that each piece in
an accepted staged interaction have no self-isomorphism that moves the instance of an unlinked
occurrence. An admissible tree has no self-isomorphism other than the identity on instances
(`Interaction.Iso.toFun_eq_self_of_isTree`), so (Rig) holds as soon as these pieces are trees
(`Rigid.of_isTree`). This module proves that finitely many classes make them trees, in two ways.

* **Finitely many first-stage classes** (`Rigid.of_finiteClasses`). With finitely many classes,
  every accepted interaction is a tree (`Execution.isTree_rep_of_finiteClasses`), in particular
  the representative of each class. This holds for every completion of either stage.
* **Finitely many direct classes** (`Rigid.of_finiteClasses_direct`), when expansion keeps
  interactions accepted. A piece `rep k` in an accepted staged interaction `ε` has a copy in the
  expansion of `ε`, which is accepted, hence a tree. **The copy of a piece in a tree is a tree**
  (`isTree_of_isTree_expand`): if a link of the piece were not a bridge, a path joining its ends
  without it would have a copy joining the ends of the link's copy in the expansion, so that the
  copy of the link would not be a bridge there either. Expansion keeps interactions accepted
  * under closure, with no condition (`Rigid.of_finiteClasses_direct_closed`): the first stage is
    closed on `A`, the second on `C ⊇ A`, and no privacy is needed;
  * under structural maximality, with the paper's conditions (L1) and (L2), both stages on `A`
    (`Rigid.of_finiteClasses_direct_maximal`).

Sources. This is the paper's Proposition 4.12 (`prop:rig-finite`, item F41 of its appendix on Lean
declarations): "(Rig) holds in each of the following cases: (1) `Ex(Ψ)` is finite; (2)
`Ex(Ψ' ⊎ Ψ)` is finite, and (L1) and (L2) hold." Its proof: "(1) By Fact 2.17, every class of `Ψ`
is a tree, and Lemma 4.11 applies. (2) If `x_κ` labels a vertex of a correct saturated `ε`, then
`exp(ε)` is a union class by Lemma 4.5, hence a tree by Fact 2.17; the copy of `δ_κ` in it is a
connected subgraph of a tree, hence a tree, and Lemma 4.11 applies." Fact 2.17 (`fact:F3`, item F34)
is `Execution.isTree_of_finiteClasses`, Lemma 4.11 (`lem:rigidity`, item F40) is
`Interaction.Iso.toFun_eq_self_of_isTree`, and Lemma 4.5 (`lem:expansion`, item F36) is
`accepted_expand_closed` and `accepted_expand_maximal`. Finiteness of an execution means finitely
many classes (`Execution.FiniteClasses`), as in the paper's Remark on finiteness. The paper states
the proposition for its star bracketing, under structural maximality on all symbols; closure is the
second completion here, and case 2 holds for it with no condition.
-/

namespace TranscendentalSyntax

universe u u' w v

namespace Staging

open Interaction

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v}

/-! ### The copy of a piece in a tree -/

section Copies

variable {Ψ : ι → Clause Symbol} {rep : K → Interaction ι}

/-- Shifting links to another block is injective. -/
theorem shiftLink_injective {d : Nat} {l l' : Link} (h : shiftLink d l = shiftLink d l') :
    l = l' := by
  obtain ⟨⟨a₁, p₁⟩, ⟨a₂, p₂⟩⟩ := l
  obtain ⟨⟨b₁, q₁⟩, ⟨b₂, q₂⟩⟩ := l'
  simp only [shiftLink, Occurrence.relabel, Prod.mk.injEq, Occurrence.mk.injEq,
    Nat.add_left_cancel_iff] at h
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
  rfl

/-- A path in a piece that avoids one of its links has a copy, in the block of an instance of the
piece in the expansion, that avoids the copy of that link. -/
theorem reaches_copy_removeLink {ε : Interaction (ι' ⊕ K)} {n : Nat} {k : K}
    (hk : ε.instances[n]? = some (.inr k)) {l : Link} {a b : Nat}
    (h : ((rep k).removeLink l).Reaches a b) :
    ((expand Ψ rep ε).removeLink (shiftLink (offset rep ε n) l)).Reaches
      (offset rep ε n + a) (offset rep ε n + b) := by
  refine Reaches.lift (offset rep ε n + ·) (fun x y hxy => Reaches.single ?_) h
  obtain ⟨l', hl', hne, hj⟩ := adjacent_removeLink.1 hxy
  refine adjacent_removeLink.2 ⟨shiftLink (offset rep ε n) l',
    List.mem_append_left _ (mem_copyLinks.2 ⟨n, k, hk, l', hl', rfl⟩),
    fun he => hne (shiftLink_injective he), ?_⟩
  simp only [shiftLink, Occurrence.relabel_inst]
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
  · exact Or.inr ⟨by rw [h1], by rw [h2]⟩

/-- **The copy of a piece in a tree is a tree.** If the expansion of `ε` is a connected tree, the
piece of each instance of `ε` is a tree: a link of the piece that is not a bridge would have its
ends joined without it, and the copy of that path would join the ends of the copy of the link
without it, in the expansion. -/
theorem isTree_of_isTree_expand {A : Symbol → Prop} {ε : Interaction (ι' ⊕ K)} {n : Nat} {k : K}
    (hk : ε.instances[n]? = some (.inr k)) (hrep : (rep k).Admissible Ψ A)
    (hc : ∀ N < (expand Ψ rep ε).instances.length, (expand Ψ rep ε).Reaches 0 N)
    (ht : (expand Ψ rep ε).IsTree) : (rep k).IsTree := by
  intro l hl
  refine ⟨hl, Classical.byContradiction fun hno => ?_⟩
  have hall : ∀ m < (rep k).instances.length, ((rep k).removeLink l).Reaches 0 m :=
    fun m hm => Classical.byContradiction fun hr => hno ⟨m, hm, hr⟩
  have hends := hrep.inst_lt_of_mem_links hl
  have hr : ((rep k).removeLink l).Reaches l.1.inst l.2.inst :=
    (hall _ hends.1).symm.trans (hall _ hends.2)
  have hL : shiftLink (offset rep ε n) l ∈ (expand Ψ rep ε).links :=
    List.mem_append_left _ (mem_copyLinks.2 ⟨n, k, hk, l, hl, rfl⟩)
  exact not_isBridge_of_reaches hc (reaches_copy_removeLink hk hr) (ht _ hL)

end Copies

/-! ### Rigidity -/

section Rigidity

variable [DecidableEq Symbol] {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
  {A C : Symbol → Prop}

/-- **(Rig) holds when the pieces are trees**: when each piece that is the clause of an instance
of an accepted staged interaction is admissible and a tree (Lemma 4.11, `lem:rigidity`). -/
theorem Rigid.of_isTree {rep : K → Interaction ι} {c : Completion}
    (h : ∀ k, (∃ ε : Interaction (ι' ⊕ K), ε.Accepted (staged Ψ' Ψ rep) C c ∧
      Sum.inr k ∈ ε.instances) → (rep k).Admissible Ψ A ∧ (rep k).IsTree) :
    Rigid Ψ' Ψ rep C c := by
  intro k hk e u hu
  obtain ⟨hadm, ht⟩ := h k hk
  exact Iso.toFun_eq_self_of_isTree hadm ht e u.inst (inst_lt_of_mem_unlinked hu)

/-- **Proposition 4.12, item 1.** If the first stage has finitely many classes, (Rig) holds, for
every completion of either stage. -/
theorem Rigid.of_finiteClasses {c₁ c : Completion} (h : Execution.FiniteClasses Ψ A c₁) :
    Rigid Ψ' Ψ (Execution.rep Ψ A c₁) C c :=
  Rigid.of_isTree fun κ _ =>
    ⟨(Execution.rep_accepted Ψ A c₁ κ).admissible, Execution.isTree_rep_of_finiteClasses h κ⟩

/-- **Proposition 4.12, item 2, for any pieces.** If the direct execution has finitely many classes
and expansion keeps interactions accepted, (Rig) holds. -/
theorem Rigid.of_finiteClasses_direct {rep : K → Interaction ι} {c : Completion}
    (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hexp : ∀ ε : Interaction (ι' ⊕ K), ε.Accepted (staged Ψ' Ψ rep) C c →
      (expand Ψ rep ε).Accepted (direct Ψ' Ψ) C c)
    (h : Execution.FiniteClasses (direct Ψ' Ψ) C c) : Rigid Ψ' Ψ rep C c := by
  refine Rigid.of_isTree fun k ⟨ε, hε, hk⟩ => ⟨hrep k, ?_⟩
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hk
  have hacc := hexp ε hε
  exact isTree_of_isTree_expand hn (hrep k) hacc.admissible.connected
    (Execution.isTree_of_finiteClasses h hacc)

/-- **Proposition 4.12, item 2, closure.** With the first stage closed on `A` and the second
closed on `C ⊇ A`, if the direct execution has finitely many classes, (Rig) holds. No condition
is needed. -/
theorem Rigid.of_finiteClasses_direct_closed (hAC : ∀ x, A x → C x)
    (h : Execution.FiniteClasses (direct Ψ' Ψ) C .closed) :
    Rigid Ψ' Ψ (Execution.rep Ψ A .closed) C .closed :=
  Rigid.of_finiteClasses_direct (fun κ => (Execution.rep_accepted Ψ A .closed κ).admissible)
    (fun _ hε => accepted_expand_closed hAC
      (fun κ => (Execution.rep_accepted Ψ A .closed κ).admissible)
      (fun κ => (Execution.rep_accepted Ψ A .closed κ).solvable) hε) h

/-- **Proposition 4.12, item 2, structural maximality.** With both stages structurally maximal on
`A`, under (L1) and (L2), if the direct execution has finitely many classes, (Rig) holds. -/
theorem Rigid.of_finiteClasses_direct_maximal
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (h : Execution.FiniteClasses (direct Ψ' Ψ) A .maximal) :
    Rigid Ψ' Ψ (Execution.rep Ψ A .maximal) A .maximal :=
  Rigid.of_finiteClasses_direct (fun κ => (Execution.rep_accepted Ψ A .maximal κ).admissible)
    (fun _ hε => accepted_expand_maximal (fun _ h => h) (fun _ h => h) hL1 hL2
      (Execution.rep_accepted Ψ A .maximal) hε) h

end Rigidity

end Staging

end TranscendentalSyntax
