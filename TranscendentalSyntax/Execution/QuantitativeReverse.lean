import TranscendentalSyntax.Execution.QuantitativeCycleLabels
import TranscendentalSyntax.Interactions.Grounding

/-!
# Reverse ground probes: local constraints

Forward indices are preserved independently of their argument
patterns. The unique reverse index has ground arguments. Thus
the two adjacent edges impose the *same* joint substitution on
each forward occurrence.
-/
namespace TranscendentalSyntax
namespace QuantitativeCycle

open Interaction ResourceInteraction FiniteUnification GroundSemantics
universe u v
variable {ι : Type u} {Symbol : Type v}

def reverseFamily (a b : Symbol) (P : ι → Term Symbol × Term Symbol)
    (s t : Term Symbol) : Option ι → Flow Symbol
  | none => ⟨b,a,t,s⟩
  | some i => ⟨a,b,(P i).1,(P i).2⟩

def probeSelection (a b : Symbol) (z : Symbol) : Prop := z = a ∨ z = b

theorem reverse_selected (a b : Symbol) (P : ι → Term Symbol × Term Symbol)
    (s t : Term Symbol) (i : Option ι) :
    probeSelection a b (reverseFamily a b P s t i).input ∧
    probeSelection a b (reverseFamily a b P s t i).output := by
  cases i
  · exact ⟨Or.inr rfl,Or.inl rfl⟩
  · exact ⟨Or.inl rfl,Or.inr rfl⟩

theorem reverse_edge_data {F : ι → Flow Symbol} {δ : Interaction ι} {A : Symbol → Prop}
    (ha : δ.Admissible (ResourceInteraction.programme F) A)
    {i j : Nat} {p q : ι} (hi : δ.instances[i]? = some p) (hj : δ.instances[j]? = some q)
    (he : Edge δ i j) (ρ : Nat → Term Symbol)
    (hρ : Solves (δ.equations (ResourceInteraction.programme F)) ρ) :
    (F p).output = (F q).input ∧
    (F p).right.subst (fun z => ρ (slot i z)) =
      (F q).left.subst (fun z => ρ (slot j z)) := by
  have hp := Interaction.literal_eq_some.mpr (pos_item (F := F) hi)
  have hq := Interaction.literal_eq_some.mpr (neg_item (F := F) hj)
  have hr := right_argument (F := F) hi
  have hl := left_argument (F := F) hj
  rcases he with he | he
  · obtain ⟨x,y,hx,hy,_,hc⟩ := ha.complementary _ he
    have ex := Option.some.inj (hx.symm.trans hp)
    have ey := Option.some.inj (hy.symm.trans hq)
    subst x
    subst y
    have heq := hρ _ (Interaction.mem_equations_of_mem_links he hr hl)
    change ((F p).right.rename (slot i)).subst ρ =
      ((F q).left.rename (slot j)).subst ρ at heq
    rw [Term.subst_rename,Term.subst_rename] at heq
    exact ⟨hc.2.1,heq⟩
  · obtain ⟨x,y,hx,hy,_,hc⟩ := ha.complementary _ he
    have ex := Option.some.inj (hx.symm.trans hq)
    have ey := Option.some.inj (hy.symm.trans hp)
    subst x
    subst y
    have heq := hρ _ (Interaction.mem_equations_of_mem_links he hl hr)
    change ((F q).left.rename (slot j)).subst ρ =
      ((F p).right.rename (slot i)).subst ρ at heq
    rw [Term.subst_rename,Term.subst_rename] at heq
    exact ⟨hc.2.1.symm,heq.symm⟩

variable {a b : Symbol} {P : ι → Term Symbol × Term Symbol} {s t : Term Symbol}
variable {δ : Interaction (Option ι)}

theorem reverse_alternates (hne : a ≠ b)
    {p q : Option ι} (h : (reverseFamily a b P s t p).output =
      (reverseFamily a b P s t q).input) :
    (p = none ∧ ∃ j, q = some j) ∨ (q = none ∧ ∃ i, p = some i) := by
  cases p with
  | none =>
    cases q with
    | none => exact False.elim (hne h)
    | some j => exact Or.inl ⟨rfl,j,rfl⟩
  | some i =>
    cases q with
    | none => exact Or.inr ⟨rfl,i,rfl⟩
    | some j => exact False.elim (hne h.symm)

theorem reverse_occurrence_match (hne : a ≠ b)
    (hs : GroundTerm s) (ht : GroundTerm t)
    (ha : δ.Accepted (ResourceInteraction.programme (reverseFamily a b P s t))
      (probeSelection a b) .closed)
    {n : Nat} {i : ι} (hi : δ.instances[n]? = some (some i)) :
    ∃ σ : Nat → Term Symbol, (P i).1.subst σ = s ∧ (P i).2.subst σ = t := by
  let F := reverseFamily a b P s t
  obtain ⟨ρ,hρ⟩ := ha.solvable
  have hn := Interaction.literal_eq_some.mpr (neg_item (F := F) hi)
  have hp := Interaction.literal_eq_some.mpr (pos_item (F := F) hi)
  have hln := ha.complete _ _ hn (Or.inl rfl)
  have hlp := ha.complete _ _ hp (Or.inr rfl)
  obtain ⟨o,ho⟩ := Interaction.exists_linked_of_mem_endpoints hln
  obtain ⟨o',ho'⟩ := Interaction.exists_linked_of_mem_endpoints hlp
  have hpos : o.pos = 1 := by
    rcases ho with he | he
    · rcases link_shape ha.admissible he with h | h
      · have he' := congrArg Occurrence.pos h.1
        cases he'
      · exact congrArg Occurrence.pos h.2
    · rcases link_shape ha.admissible he with h | h
      · exact congrArg Occurrence.pos h.1
      · have he' := congrArg Occurrence.pos h.2
        cases he'
  have hneg : o'.pos = 0 := by
    rcases ho' with he | he
    · rcases link_shape ha.admissible he with h | h
      · exact congrArg Occurrence.pos h.2
      · have he' := congrArg Occurrence.pos h.1
        cases he'
    · rcases link_shape ha.admissible he with h | h
      · have he' := congrArg Occurrence.pos h.2
        cases he'
      · exact congrArg Occurrence.pos h.1
  have he₁ : Edge δ o.inst n := by
    have he : o = pos o.inst := by cases o; simp_all [pos]
    unfold Edge
    rw [← he]
    exact ho.symm
  have he₂ : Edge δ n o'.inst := by
    have he : o' = neg o'.inst := by cases o'; simp_all [neg]
    unfold Edge
    rw [← he]
    exact ho'
  have hb₁ := (edge_bound ha.admissible he₁).1
  have hb₂ := (edge_bound ha.admissible he₂).2
  let j := δ.instances[o.inst]
  let k := δ.instances[o'.inst]
  have hj : δ.instances[o.inst]? = some j := List.getElem?_eq_getElem hb₁
  have hk : δ.instances[o'.inst]? = some k := List.getElem?_eq_getElem hb₂
  obtain ⟨hport,harg⟩ := reverse_edge_data ha.admissible hj hi he₁ ρ hρ
  obtain ⟨hport',harg'⟩ := reverse_edge_data ha.admissible hi hk he₂ ρ hρ
  have hj' : j = none := by
    rcases reverse_alternates hne hport with h | h
    · exact h.1
    · cases h.1
  have hk' : k = none := by
    rcases reverse_alternates hne hport' with h | h
    · cases h.1
    · exact h.1
  rw [hj'] at harg
  rw [hk'] at harg'
  exact ⟨fun z => ρ (slot n z),harg.symm.trans (hs _),harg'.trans (ht _)⟩

end QuantitativeCycle
end TranscendentalSyntax
