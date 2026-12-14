import TranscendentalSyntax.Execution.GroundProbe
import TranscendentalSyntax.Execution.GroundClasses

/-!
# The characteristic marker forces a matching pair

A singleton residual has exactly one unlinked occurrence. All unlinked
occurrences are probe markers, so there is exactly one probe instance.
The two ends of any flow must join that probe, giving the desired
joint substitution on both arguments.
-/
namespace TranscendentalSyntax
namespace GroundProbe

open GroundSemantics FiniteUnification
universe u v
variable {ι : Type u} {Symbol : Type v}
variable {a b : Symbol} {P : ι → Option (Pair Symbol)} {s t m : Term Symbol}
variable {δ : Interaction (Option ι)}

theorem unique_probe_of_marker [DecidableEq Symbol]
    (ha : δ.Accepted (tested a b P s t m) (selected a b) .closed)
    (hm : GroundInstance (δ.resolvent (tested a b P s t m)) [.term m]) :
    ∃ n : Nat, δ.instances[n]? = some none ∧ ∀ j : Nat, δ.instances[j]? = some none → j = n := by
  obtain ⟨_,θ,hθ⟩ := hm
  have hl := hθ.length_eq
  change ((δ.resolvent (tested a b P s t m)).map (Item.subst θ)).length = 1 at hl
  rw [List.length_map] at hl
  unfold Interaction.resolvent at hl
  rw [Interaction.length_resolventWith] at hl
  cases hu : δ.unlinked (tested a b P s t m) with
  | nil => simp [hu] at hl
  | cons o os =>
    rw [hu] at hl
    have hos : os = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst os
    have ho : o ∈ δ.unlinked (tested a b P s t m) := by rw [hu]; simp
    obtain ⟨hn,_⟩ := unlinked_probe ha ho
    refine ⟨o.inst,hn,?_⟩
    intro j hj
    have hp := probe_marker ha.admissible hj
    rw [hu,List.mem_singleton] at hp
    exact congrArg Occurrence.inst hp

theorem flow_from_marker [DecidableEq Symbol] (hne : a ≠ b)
    (hs : GroundTerm s) (ht : GroundTerm t)
    (ha : δ.Accepted (tested a b P s t m) (selected a b) .closed)
    (hm : GroundInstance (δ.resolvent (tested a b P s t m)) [.term m]) :
    PairSupport P s t := by
  obtain ⟨n,hn,hunique⟩ := unique_probe_of_marker ha hm
  obtain ⟨ρ,hρ⟩ := ha.solvable
  have hp : δ.literal (tested a b P s t m) ⟨n,0⟩ = some ⟨.pos,a,s⟩ :=
    Interaction.literal_eq_some.mpr (Interaction.item_eq_some.mpr ⟨none,hn,rfl⟩)
  obtain ⟨q,k,_,hk,hc,harg⟩ := partner ha.admissible ρ hρ hp
    (ha.complete _ _ hp (Or.inl rfl))
  obtain ⟨i,u,v,hi,hP,_,rfl⟩ := partner_of_probe hne hk hc
  have hright : δ.literal (tested a b P s t m) ⟨q.inst,1⟩ = some ⟨.pos,b,v⟩ :=
    Interaction.literal_eq_some.mpr (Interaction.item_eq_some.mpr
      ⟨some i,hi,by simp [tested,family,hP,flowClause]⟩)
  obtain ⟨q',k',_,hk',hc',harg'⟩ := partner ha.admissible ρ hρ hright
    (ha.complete _ _ hright (Or.inr rfl))
  obtain ⟨hn',_,rfl⟩ := partner_of_output hne hk' hc'
  -- Both ends use the same flow-instance substitution.
  exact ⟨hs,ht,i,u,v,hP,fun z => ρ (slot q.inst z),
    harg.symm.trans (hs _),harg'.trans (ht _)⟩

/-- An explicit two-instance interaction for a matching flow. -/
def witness (i : ι) : Interaction (Option ι) :=
  ⟨[some i,none],[(⟨0,0⟩,⟨1,0⟩),(⟨0,1⟩,⟨1,1⟩)]⟩

def witnessSub (ρ : Nat → Term Symbol) : Nat → Term Symbol :=
  fun z => ρ ((unslot z).map Prod.snd |>.getD 0)

@[simp] theorem witnessSub_slot (ρ : Nat → Term Symbol) (n z : Nat) :
    witnessSub ρ (slot n z) = ρ z := by simp [witnessSub]

theorem witness_accepted (i : ι) (u v : Term Symbol) (hP : P i = some (u,v))
    (ρ : Nat → Term Symbol) (hu : u.subst ρ = s) (hv : v.subst ρ = t)
    (hs : GroundTerm s) (ht : GroundTerm t) :
    (witness i).Accepted (tested a b P s t m) (selected a b) .closed := by
  have h₁ : (witness i).literal (tested a b P s t m) ⟨0,0⟩ = some ⟨.neg,a,u⟩ := by
    simp [witness,Interaction.literal,Interaction.item,tested,family,hP,flowClause]
  have h₂ : (witness i).literal (tested a b P s t m) ⟨0,1⟩ = some ⟨.pos,b,v⟩ := by
    simp [witness,Interaction.literal,Interaction.item,tested,family,hP,flowClause]
  have h₃ : (witness i).literal (tested a b P s t m) ⟨1,0⟩ = some ⟨.pos,a,s⟩ := rfl
  have h₄ : (witness i).literal (tested a b P s t m) ⟨1,1⟩ = some ⟨.neg,b,t⟩ := rfl
  refine ⟨⟨by simp [witness],?_,by change ([⟨0,0⟩,⟨1,0⟩,⟨0,1⟩,⟨1,1⟩] : List Occurrence).Nodup; decide,?_⟩,⟨witnessSub ρ,?_⟩,?_⟩
  · intro l hl
    simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨_,_,h₁,h₃,Or.inl rfl,by change Sign.neg ≠ Sign.pos; decide,rfl,ρ,Term.var,hu.trans (Term.subst_id s).symm⟩
    · exact ⟨_,_,h₂,h₄,Or.inr rfl,by change Sign.pos ≠ Sign.neg; decide,rfl,ρ,Term.var,hv.trans (Term.subst_id t).symm⟩
  · intro n hn
    change n < 2 at hn
    have he : n = 0 ∨ n = 1 := by omega
    rcases he with rfl | rfl
    · exact .refl 0
    · exact .tail (.refl 0) ⟨(⟨0,0⟩,⟨1,0⟩),by simp [witness],Or.inl ⟨rfl,rfl⟩⟩
  · apply Interaction.solves_equations_iff.mpr
    intro l hl x y hx hy
    simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · have hx' : (u.rename (slot 0)) = x :=
        Option.some.inj ((Interaction.argument_eq_some.mpr ⟨_,h₁,rfl⟩).symm.trans hx)
      have hy' : (s.rename (slot 1)) = y :=
        Option.some.inj ((Interaction.argument_eq_some.mpr ⟨_,h₃,rfl⟩).symm.trans hy)
      rw [← hx',← hy',Term.subst_rename,Term.subst_rename]
      simp only [witnessSub_slot]
      exact hu.trans (hs _).symm
    · have hx' : (v.rename (slot 0)) = x :=
        Option.some.inj ((Interaction.argument_eq_some.mpr ⟨_,h₂,rfl⟩).symm.trans hx)
      have hy' : (t.rename (slot 1)) = y :=
        Option.some.inj ((Interaction.argument_eq_some.mpr ⟨_,h₄,rfl⟩).symm.trans hy)
      rw [← hx',← hy',Term.subst_rename,Term.subst_rename]
      simp only [witnessSub_slot]
      exact hv.trans (ht _).symm
  · intro o l hl _
    rcases literal_cases hl with ⟨hi,hk,_⟩ | ⟨hi,hk,_⟩ |
      ⟨j,U,V,hi,hj,hk,_⟩ | ⟨j,U,V,hi,hj,hk,_⟩
    all_goals
      have hbound := (List.getElem?_eq_some_iff.mp hi).1
      change o.inst < 2 at hbound
      have hcases : o.inst = 0 ∨ o.inst = 1 := by omega
      rcases o with ⟨n,k⟩
      rcases hcases with hn | hn <;> simp_all [witness,Interaction.endpoints]

theorem witness_resolvent [DecidableEq Symbol] (i : ι) (u v : Term Symbol)
    (hP : P i = some (u,v)) (ρ : Nat → Term Symbol)
    (hu : u.subst ρ = s) (hv : v.subst ρ = t)
    (hs : GroundTerm s) (ht : GroundTerm t) (hm : GroundTerm m) :
    SymbolicSupport (tested a b P s t m) (selected a b) [.term m] := by
  have ha := witness_accepted (a := a) (b := b) (m := m) i u v hP ρ hu hv hs ht
  refine ⟨witness i,ha,?_,?_⟩
  · intro θ
    change [Item.term (m.subst θ)] = [.term m]
    rw [hm θ]
  · have he : (witness i).unlinked (tested a b P s t m) = [⟨1,2⟩] := by
      simp [witness,Interaction.unlinked,Interaction.occurrences,Interaction.endpoints,
        tested,family,hP,flowClause,probe,List.range_succ]
    have hitem : (witness i).item (tested a b P s t m) ⟨1,2⟩ = some (.term m) := rfl
    refine ⟨Term.var,?_⟩
    unfold Interaction.resolvent
    rw [Interaction.resolventWith,he]
    simp only [List.filterMap_cons,List.filterMap_nil,hitem,Option.map_some,Item.rename,Item.subst]
    rw [hm (fun y => Term.var (slot 1 y)),hm ((Interaction.unifier (tested a b P s t m) (witness i)).getD Term.var)]
    change [Item.term (m.subst Term.var)].Perm [.term m]
    rw [hm Term.var]

theorem marker_iff [DecidableEq Symbol] (hne : a ≠ b)
    (hs : GroundTerm s) (ht : GroundTerm t) (hm : GroundTerm m) :
    ClassGroundSupport (tested a b P s t m) (selected a b) [.term m] ↔ PairSupport P s t := by
  rw [← symbolic_class_iff]
  constructor
  · rintro ⟨δ,hδ,hD⟩
    exact flow_from_marker hne hs ht hδ hD
  · rintro ⟨_,_,i,u,v,hP,ρ,hu,hv⟩
    exact witness_resolvent i u v hP ρ hu hv hs ht hm

end GroundProbe
end TranscendentalSyntax
