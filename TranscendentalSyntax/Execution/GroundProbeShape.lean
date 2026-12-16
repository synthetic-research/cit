import TranscendentalSyntax.Execution.GroundProbeMarker
import TranscendentalSyntax.Execution.ResourceInteraction

/-!
# Shape of any successful characteristic probe interaction

The marker theorem needs only one matching flow. This strengthens
it to a statement about every existing instance: exactly one probe
and one flow, and no scalar instances.
-/
namespace TranscendentalSyntax
namespace GroundProbe

open GroundSemantics
universe u v
variable {ι : Type u} {Symbol : Type v}
variable {a b : Symbol} {P : ι → Option (Pair Symbol)} {s t m : Term Symbol}
variable {δ : Interaction (Option ι)}

theorem marker_instance_shape [DecidableEq Symbol] (hne : a ≠ b)
    (ha : δ.Accepted (tested a b P s t m) (selected a b) .closed)
    (hm : GroundInstance (δ.resolvent (tested a b P s t m)) [.term m]) :
    ∃ (n j : Nat) (i : ι) (u v : Term Symbol),
      n ≠ j ∧ δ.instances[n]? = some none ∧ δ.instances[j]? = some (some i) ∧
      P i = some (u,v) ∧ ∀ k < δ.instances.length, k = n ∨ k = j := by
  obtain ⟨n,hn,hunique⟩ := unique_probe_of_marker ha hm
  obtain ⟨ρ,hρ⟩ := ha.solvable
  have hp : δ.literal (tested a b P s t m) ⟨n,0⟩ = some ⟨.pos,a,s⟩ :=
    Interaction.literal_eq_some.mpr (Interaction.item_eq_some.mpr ⟨none,hn,rfl⟩)
  obtain ⟨q,l,hlink,hl,hc,_⟩ := partner ha.admissible ρ hρ hp
    (ha.complete _ _ hp (Or.inl rfl))
  obtain ⟨i,u,v,hi,hP,hpos,_⟩ := partner_of_probe hne hl hc
  have hne' : n ≠ q.inst := by
    intro he
    rw [he,hi] at hn
    cases hn
  refine ⟨n,q.inst,i,u,v,hne',hn,hi,hP,?_⟩
  intro k hk
  cases hidx : δ.instances[k]? with
  | none =>
    have he := List.getElem?_eq_getElem hk
    rw [hidx] at he
    cases he
  | some idx =>
    cases idx with
    | none => exact Or.inl (hunique k hidx)
    | some i' =>
      cases hP' : P i' with
      | none =>
        -- A scalar instance cannot have any adjacent instance.
        have hno : ∀ o : Occurrence, o.inst = k → o ∉ δ.endpoints := by
          intro o ho he
          obtain ⟨w,hw⟩ := ha.admissible.exists_literal he
          obtain ⟨i'',hidx',hitem⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp hw)
          rw [ho,hidx] at hidx'
          have he' := Option.some.inj hidx'
          subst i''
          simp [tested,family,hP'] at hitem
        have hAdj : ∀ j, ¬ δ.Adjacent k j := by
          intro j hj
          obtain ⟨l,hl,he | he⟩ := hj
          · exact hno l.1 he.1 (Interaction.mem_endpoints.mpr ⟨l,hl,Or.inl rfl⟩)
          · exact hno l.2 he.2 (Interaction.mem_endpoints.mpr ⟨l,hl,Or.inr rfl⟩)
        have hr : δ.Reaches k n := (ha.admissible.connected k hk).symm.trans
          (ha.admissible.connected n ((List.getElem?_eq_some_iff.mp hn).1))
        have hreach : ∀ j, δ.Reaches k j → j = k := by
          intro j hreach
          induction hreach with
          | refl => rfl
          | tail _ hj ih =>
            rw [ih] at hj
            exact False.elim (hAdj _ hj)
        have he := hreach n hr
        rw [he,hidx] at hn
        cases hn
      | some uv =>
        obtain ⟨U,V⟩ := uv
        have hleft : δ.literal (tested a b P s t m) ⟨k,0⟩ = some ⟨.neg,a,U⟩ :=
          Interaction.literal_eq_some.mpr (Interaction.item_eq_some.mpr
            ⟨some i',hidx,by simp [tested,family,hP',flowClause]⟩)
        obtain ⟨q',l',hlink',hl',hc',_⟩ := partner ha.admissible ρ hρ hleft
          (ha.complete _ _ hleft (Or.inl rfl))
        obtain ⟨hn',hpos',_⟩ := partner_of_input hne hl' hc'
        have he : q' = ⟨n,0⟩ := by
          have hinst := hunique q'.inst hn'
          cases q'
          simp_all
        rw [he] at hlink'
        have he' := ResourceInteraction.linked_unique ha.admissible.disjoint hlink hlink'.symm
        exact Or.inr (congrArg Occurrence.inst he'.symm)

end GroundProbe
end TranscendentalSyntax
