import TranscendentalSyntax.Execution.Replacement

/-!
# The resolvent of a replacement

Lemma 2.9 (RES-010), "Replacing instances", of Paper IV (Resources) at main 2edd31c7, part (2).
Take the data of part (1) (`Replaces`, in `Execution/Replacement.lean`) for an admissible
interaction `δ` of `P` and a unifier `θ` of its equations. The equations of `δ.replace i' s`
then have a principal unifier, the paper's `θ_Γ'`, and:

* `replace_factors_of_principal`, the display of part (2): for every principal unifier `ν` of
  these equations and some substitution `σ`, at every occurrence of `δ` that holds an item, `θ`
  shows the item that `ν` followed by `σ` shows at the moved occurrence;
* `replace_factors`: the same for the principal unifier `μ'` that `unifier` computes;
* `unlinked_replace`: the unlinked occurrences of `δ.replace i' s` are, up to order, the moves of
  those of `δ`;
* `instanceOf_resolvent_replace`: so the unlinked items of `δ` under `θ`, its resolvent with `θ`,
  form an instance of the resolvent of `δ.replace i' s`, up to order;
* `instanceOf_resolvent_replace_of_unifier`: in particular, when `θ` is the principal unifier of
  the equations of `δ`, the resolvent of `δ` is an instance of that of `δ.replace i' s`.

The proof is the paper's. `replaceSubst ρ` unifies the equations of `δ.replace i' s`
(`replace_solves`), so it factors through `ν` by some `σ`, and the first display of the proof
(`itemWith_replace`) gives the display of part (2). The moves are injective on the occurrences
of `δ`, onto those of `δ.replace i' s`, and send the endpoints of `δ` onto those of
`δ.replace i' s`, so they send the unlinked occurrences of `δ` onto those of `δ.replace i' s`.
The paper asks that `δ` be accepted under completeness; these lemmas ask only that it be
admissible.

Uses, from the core: `Term` with `subst`; `Clause`, `Clause.InstanceOf`; `Occurrence` with `inst`
and `pos`; `Interaction` with `instances`, `item`, `itemWith`, `occurrences`, `unlinked`,
`equations`, `unifier`, `resolvent` and `resolventWith`; `Interaction.Admissible`,
`Interaction.Admissible.exists_item`; `Interaction.mem_occurrences`,
`Interaction.mem_occurrences_iff`, `Interaction.mem_unlinked`, `Interaction.mem_unlinked_iff`,
`Interaction.unlinked_nodup`, `Interaction.unifier_principal`, `Interaction.solvable_iff_unifier`,
`Interaction.resolventWith_subst`, `Interaction.perm_resolventWith_of_unlinked`;
`FiniteUnification.Solves`, `FiniteUnification.Principal`; from `Execution/Replacement.lean`,
`Interaction.moveOcc`, `Interaction.replace`, `Interaction.replaceSubst`, `Interaction.Replaces`
with `item` and `surj`, `Interaction.getElem?_replace`, `Interaction.moveOcc_inj`,
`Interaction.itemWith_replace`, `Interaction.endpoints_replace`, `Interaction.replace_solves`.
-/

namespace TranscendentalSyntax
namespace Interaction

open FiniteUnification

universe u u' v
variable {ι : Type u} {ι' : Type u'} {Symbol : Type v}
variable {P : ι → Clause Symbol} {P' : ι' → Clause Symbol} {δ : Interaction ι}
  {θ : Nat → Term Symbol} {i' : Nat → ι'} {s : Nat → Nat → Nat} {ρ : Nat → Nat → Term Symbol}

/-- **Lemma 2.9(2) (RES-010)**, its display, for every principal unifier: for any principal
unifier `ν` of the equations of `δ.replace i' s`, the paper's `θ_Γ'`, and some substitution `σ`,
`ν` followed by `σ` shows at each moved occurrence the item that `θ` shows at the occurrence of
`δ`. -/
theorem replace_factors_of_principal (h : Replaces P P' δ θ i' s ρ) {A : Symbol → Prop}
    (hδ : δ.Admissible P A) (hθ : Solves (δ.equations P) θ) {ν : Nat → Term Symbol}
    (hν : Principal ((δ.replace i' s).equations P') ν) :
    ∃ σ : Nat → Term Symbol, ∀ o x, δ.item P o = some x →
      (δ.replace i' s).itemWith P' (fun v => (ν v).subst σ) (moveOcc s o) =
        δ.itemWith P θ o := by
  obtain ⟨σ, hσ⟩ := hν.2 _ (replace_solves h hδ hθ)
  refine ⟨σ, fun o x ho => ?_⟩
  have hf : (fun v => (ν v).subst σ) = replaceSubst ρ := funext fun v => (hσ v).symm
  rw [hf, itemWith_replace h ho]

/-- **Lemma 2.9(2) (RES-010)**, its display: for the principal unifier `μ'` of the equations of
`δ.replace i' s` that `unifier` computes and some substitution `σ`, `μ'` followed by `σ` shows at
each moved occurrence the item that `θ` shows at the occurrence of `δ`. -/
theorem replace_factors [DecidableEq Symbol] (h : Replaces P P' δ θ i' s ρ)
    {A : Symbol → Prop} (hδ : δ.Admissible P A) (hθ : Solves (δ.equations P) θ)
    {μ' : Nat → Term Symbol} (hμ : (δ.replace i' s).unifier P' = some μ') :
    ∃ σ : Nat → Term Symbol, ∀ o x, δ.item P o = some x →
      (δ.replace i' s).itemWith P' (fun v => (μ' v).subst σ) (moveOcc s o) =
        δ.itemWith P θ o :=
  replace_factors_of_principal h hδ hθ (unifier_principal hμ)

/-- The unlinked occurrences of `δ.replace i' s` are, up to order, the moves of those of `δ`:
the moves are injective on the occurrences of `δ`, onto those of `δ.replace i' s`, and send the
endpoints of `δ` onto those of `δ.replace i' s`. -/
theorem unlinked_replace (h : Replaces P P' δ θ i' s ρ) {A : Symbol → Prop}
    (hδ : δ.Admissible P A) :
    ((δ.replace i' s).unlinked P').Perm ((δ.unlinked P).map (moveOcc s)) := by
  have hun : ∀ {o}, o ∈ δ.unlinked P → o ∈ δ.occurrences P := fun ho => (mem_unlinked.1 ho).1
  refine (List.perm_ext_iff_of_nodup unlinked_nodup (List.pairwise_map.2
    (List.Pairwise.imp_of_mem (fun h₁ h₂ hne he => hne (moveOcc_inj h (hun h₁) (hun h₂) he))
      unlinked_nodup))).2 fun o' => ?_
  rw [mem_unlinked, endpoints_replace, List.mem_map, List.mem_map]
  constructor
  · rintro ⟨ho', hne⟩
    obtain ⟨i₁, hi₁, hr₁⟩ := mem_occurrences.1 ho'
    have hn : o'.inst < δ.instances.length := by
      have := (List.getElem?_eq_some_iff.1 hi₁).1
      simpa [replace] using this
    rw [getElem?_replace hn] at hi₁
    obtain rfl := Option.some.inj hi₁
    obtain ⟨r, hr, hsr⟩ := h.surj o'.inst δ.instances[o'.inst] o'.pos
      (List.getElem?_eq_some_iff.2 ⟨hn, rfl⟩) hr₁
    have hm : moveOcc s ⟨o'.inst, r⟩ = o' := by
      show (⟨o'.inst, s o'.inst r⟩ : Occurrence) = o'
      rw [hsr]
    refine ⟨⟨o'.inst, r⟩, mem_unlinked.2 ⟨mem_occurrences.2 ⟨_, ?_, hr⟩, fun he => ?_⟩, hm⟩
    · exact List.getElem?_eq_some_iff.2 ⟨hn, rfl⟩
    · exact hne ⟨_, he, hm⟩
  · rintro ⟨o, ho, rfl⟩
    obtain ⟨hocc, hnot⟩ := mem_unlinked.1 ho
    obtain ⟨i, hi, hr⟩ := mem_occurrences.1 hocc
    obtain ⟨x', hx', -⟩ := h.item o.inst i o.pos _ hi (List.getElem?_eq_some_iff.2 ⟨hr, rfl⟩)
    refine ⟨mem_occurrences.2 ⟨i' o.inst, getElem?_replace (List.getElem?_eq_some_iff.1 hi).1,
      (List.getElem?_eq_some_iff.1 hx').1⟩, ?_⟩
    rintro ⟨e, he, hee⟩
    exact hnot (moveOcc_inj h (mem_occurrences_iff.2 (hδ.exists_item he)) hocc hee ▸ he)

/-- **Lemma 2.9(2) (RES-010)**: the unlinked items of `δ` under `θ`, its resolvent with `θ`, form
an instance of the resolvent of `δ.replace i' s`, up to order. -/
theorem instanceOf_resolvent_replace [DecidableEq Symbol] (h : Replaces P P' δ θ i' s ρ)
    {A : Symbol → Prop} (hδ : δ.Admissible P A) (hθ : Solves (δ.equations P) θ) :
    Clause.InstanceOf ((δ.replace i' s).resolvent P') (δ.resolventWith P θ) := by
  obtain ⟨μ', hμ⟩ := solvable_iff_unifier.1 ⟨_, replace_solves h hδ hθ⟩
  obtain ⟨σ, hσ⟩ := replace_factors h hδ hθ hμ
  refine ⟨σ, ?_⟩
  rw [resolvent, hμ, Option.getD_some, resolventWith_subst]
  refine perm_resolventWith_of_unlinked (moveOcc s) (unlinked_replace h hδ) fun o ho => ?_
  obtain ⟨x, hx⟩ := (mem_unlinked_iff.1 ho).1
  exact hσ o x hx

/-- **Lemma 2.9(2) (RES-010)**, its last sentence: when `θ` is the principal unifier of the
equations of `δ`, the resolvent of `δ` is an instance of the resolvent of `δ.replace i' s`, up
to order. -/
theorem instanceOf_resolvent_replace_of_unifier [DecidableEq Symbol]
    (h : Replaces P P' δ θ i' s ρ) {A : Symbol → Prop} (hδ : δ.Admissible P A)
    (hθ : δ.unifier P = some θ) :
    Clause.InstanceOf ((δ.replace i' s).resolvent P') (δ.resolvent P) := by
  have hres : δ.resolvent P = δ.resolventWith P θ := by
    rw [resolvent, hθ, Option.getD_some]
  rw [hres]
  exact instanceOf_resolvent_replace h hδ (unifier_principal hθ).1

end Interaction
end TranscendentalSyntax
