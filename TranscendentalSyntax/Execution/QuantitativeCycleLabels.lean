import TranscendentalSyntax.Execution.QuantitativeCycle

/-!
# Recover source labels on a cyclic interaction

The unlabelled cycle isomorphism orders all source occurrences.
Pulling back their actual source indices restores a labelled cycle
without changing the matching or collapsing duplicate source indices.
-/
namespace TranscendentalSyntax
namespace QuantitativeCycle

open Interaction
universe u v
variable {ι : Type u} {Symbol : Type v}

theorem labelled_cycle {F : ι → ResourceInteraction.Flow Symbol}
    {δ : Interaction ι} {A : Symbol → Prop}
    (ha : δ.Accepted (ResourceInteraction.programme F) A .closed)
    (hA : ∀ i, A (F i).input ∧ A (F i).output) :
    ∃ w : List ι, w.length = δ.instances.length ∧ Isomorphic (cycle w) δ := by
  obtain ⟨e⟩ := unlabelled_cycle ha hA
  have hn : 0 < δ.instances.length := List.length_pos_iff.mpr ha.admissible.nonempty
  let i₀ := δ.instances[0]
  let w := (List.range δ.instances.length).map fun n => (δ.instances[e.toFun n]?).getD i₀
  have hw : w.length = δ.instances.length := by simp [w]
  have hlabel : ∀ n < δ.instances.length, w[n]? = δ.instances[e.toFun n]? := by
    intro n h
    have he := e.toFun_lt n (by simpa using h)
    have he' : e.toFun n < δ.instances.length := by simpa using he
    rw [show w = (List.range δ.instances.length).map (fun n => (δ.instances[e.toFun n]?).getD i₀) from rfl,
      List.getElem?_map,List.getElem?_range h,List.getElem?_eq_getElem he']
    simp only [Option.map_some,List.getElem?_eq_getElem he',Option.getD_some]
  refine ⟨w,hw,⟨{
    toFun := e.toFun
    invFun := e.invFun
    toFun_lt := ?_
    invFun_lt := ?_
    left_inv := ?_
    right_inv := ?_
    label := ?_
    links_fwd := ?_
    links_bwd := ?_ }⟩⟩
  · intro n h
    have he := e.toFun_lt n (by simpa [hw] using h)
    simpa using he
  · intro n h
    have he := e.invFun_lt n (by simpa using h)
    simpa [hw] using he
  · intro n h
    exact e.left_inv n (by simpa [hw] using h)
  · intro n h
    exact e.right_inv n (by simpa using h)
  · intro n h
    exact (hlabel n (by simpa [hw] using h)).symm
  · intro l hl
    change l ∈ (Examples.Loop.cycle w.length).links at hl
    rw [hw] at hl
    exact e.links_fwd l hl
  · intro l hl
    have he := e.links_bwd l hl
    change (Examples.Loop.cycle w.length).Linked _ _
    rwa [hw]

end QuantitativeCycle
end TranscendentalSyntax
