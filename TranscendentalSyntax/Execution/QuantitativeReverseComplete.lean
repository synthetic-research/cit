import TranscendentalSyntax.Execution.QuantitativeReverseSound
import TranscendentalSyntax.Interactions.Slots
import TranscendentalSyntax.Interactions.Transfer
import TranscendentalSyntax.Examples.Loop

/-!
# Realization of cyclic words

A compatible family of local instances is sufficient for a closed
cycle. The joint substitution is assembled on the core's disjoint
slots. Connectivity and disjointness come from the existing loop
cycle, whose links are identical.
-/
namespace TranscendentalSyntax
namespace QuantitativeCycle

open Interaction ResourceInteraction FiniteUnification GroundSemantics
universe u v
variable {ι : Type u} {Symbol : Type v}

def merged (σ : Nat → Nat → Term Symbol) (z : Nat) : Term Symbol :=
  match unslot z with
  | some (n,x) => σ n x
  | none => .var z

@[simp] theorem merged_slot (σ : Nat → Nat → Term Symbol) (n x : Nat) :
    merged σ (slot n x) = σ n x := by simp [merged]

theorem cycle_accepted_of_local (F : ι → Flow Symbol) (A : Symbol → Prop)
    (w : List ι) (hn : 0 < w.length)
    (hA : ∀ i, A (F i).input ∧ A (F i).output)
    (σ : Nat → Nat → Term Symbol)
    (hlocal : ∀ n (p q : ι), w[n]? = some p → w[(n+1)%w.length]? = some q →
      (F p).input = (F q).output ∧ (F p).left.subst (σ n) =
        (F q).right.subst (σ ((n+1)%w.length))) :
    (cycle w).Accepted (ResourceInteraction.programme F) A .closed := by
  let δ := cycle w
  let γ := Examples.Loop.cycle w.length
  have hg := Examples.Loop.cycle_accepted (b := ()) (A := fun _ => True) trivial .closed hn
  have hlink : ∀ l ∈ δ.links, ∃ (n : Nat) (p q : ι),
      l = (neg n,pos ((n+1)%w.length)) ∧
      w[n]? = some p ∧ w[(n+1)%w.length]? = some q := by
    intro l hl
    obtain ⟨n,hn',rfl⟩ := List.mem_map.mp hl
    have hb := List.mem_range.mp hn'
    have hb' : (n+1)%w.length < w.length := Nat.mod_lt _ hn
    exact ⟨n,w[n],w[(n+1)%w.length],rfl,List.getElem?_eq_getElem hb,List.getElem?_eq_getElem hb'⟩
  have had : δ.Admissible (ResourceInteraction.programme F) A := by
    refine ⟨List.length_pos_iff.mp hn,?_,hg.admissible.disjoint,?_⟩
    · intro l hl
      obtain ⟨n,p,q,rfl,hp,hq⟩ := hlink l hl
      obtain ⟨hport,harg⟩ := hlocal n p q hp hq
      exact ⟨_,_,Interaction.literal_eq_some.mpr (neg_item (F := F) hp),
        Interaction.literal_eq_some.mpr (pos_item (F := F) hq),
        (hA p).1,by change Sign.neg ≠ Sign.pos; decide,hport,σ n,σ ((n+1)%w.length),harg⟩
    · intro m hm
      apply (Interaction.reaches_iff_of_links (δ := γ) (δ' := δ) rfl).mp
      change m < w.length at hm
      exact hg.admissible.connected m (by simpa [γ] using hm)
  refine ⟨had,⟨merged σ,?_⟩,?_⟩
  · apply Interaction.solves_equations_iff.mpr
    intro l hl x y hx hy
    obtain ⟨n,p,q,rfl,hp,hq⟩ := hlink l hl
    have ex := Option.some.inj ((left_argument (F := F) hp).symm.trans hx)
    have ey := Option.some.inj ((right_argument (F := F) hq).symm.trans hy)
    rw [← ex,← ey,Term.subst_rename,Term.subst_rename]
    simp only [merged_slot]
    exact (hlocal n p q hp hq).2
  · intro o a ho _
    have hb := Interaction.inst_lt_of_literal_eq_some ho
    have hg' : o.inst < γ.instances.length := by simpa [γ] using hb
    have hi : γ.instances[o.inst]? = some () := by
      rw [List.getElem?_eq_getElem hg']
    have hshape := literal_shape ho
    rcases hshape with ⟨hp,_⟩ | ⟨hp,_⟩
    · have he : γ.literal (Examples.Loop.Φ ()) o = some ⟨.pos,(),.var 0⟩ := by
        apply Interaction.literal_eq_some.mpr
        exact Interaction.item_eq_some.mpr ⟨(),hi,by simp [Examples.Loop.Φ,Examples.Loop.clause,hp]⟩
      exact hg.complete o _ he trivial
    · have he : γ.literal (Examples.Loop.Φ ()) o = some ⟨.neg,(),.var 0⟩ := by
        apply Interaction.literal_eq_some.mpr
        exact Interaction.item_eq_some.mpr ⟨(),hi,by simp [Examples.Loop.Φ,Examples.Loop.clause,hp]⟩
      exact hg.complete o _ he trivial

theorem reverse_cycle_complete (a b : Symbol) (P : ι → Term Symbol × Term Symbol)
    (s t : Term Symbol) (hs : GroundTerm s) (ht : GroundTerm t)
    (w : List (Option ι)) (hn : 0 < w.length) (ha : Alternating w)
    (hm : ∀ (n : Nat) i, w[n]? = some (some i) → Matches P s t i) :
    (cycle w).Accepted (ResourceInteraction.programme (reverseFamily a b P s t))
      (probeSelection a b) .closed := by
  classical
  let σ : Nat → Nat → Term Symbol := fun n =>
    if h : ∃ i, w[n]? = some (some i) then Classical.choose (hm n (Classical.choose h) (Classical.choose_spec h))
    else Term.var
  have hσ : ∀ (n : Nat) i, w[n]? = some (some i) →
      (P i).1.subst (σ n) = s ∧ (P i).2.subst (σ n) = t := by
    intro n i hi
    have he : ∃ j, w[n]? = some (some j) := ⟨i,hi⟩
    have hj : Classical.choose he = i :=
      Option.some.inj (Option.some.inj ((Classical.choose_spec he).symm.trans hi))
    dsimp [σ]
    rw [dite_eq_left he]
    let τ := Classical.choose (hm n (Classical.choose he) (Classical.choose_spec he))
    have h : (P (Classical.choose he)).1.subst τ = s ∧
        (P (Classical.choose he)).2.subst τ = t := Classical.choose_spec (hm n (Classical.choose he) (Classical.choose_spec he))
    change (P i).1.subst τ = s ∧ (P i).2.subst τ = t
    rw [← hj]
    exact h
  apply cycle_accepted_of_local _ _ w hn (reverse_selected a b P s t) σ
  intro n p q hp hq
  have hb := (List.getElem?_eq_some_iff.mp hp).1
  rcases ha n hb with ⟨h₁,i,h₂⟩ | ⟨h₁,i,h₂⟩
  · have ep := Option.some.inj (hp.symm.trans h₁)
    have eq := Option.some.inj (hq.symm.trans h₂)
    subst p
    subst q
    exact ⟨rfl,(ht _).trans (hσ _ _ h₂).2.symm⟩
  · have eq := Option.some.inj (hq.symm.trans h₁)
    have ep := Option.some.inj (hp.symm.trans h₂)
    subst p
    subst q
    exact ⟨rfl,(hσ _ _ h₂).1.trans (hs _).symm⟩

end QuantitativeCycle
end TranscendentalSyntax
