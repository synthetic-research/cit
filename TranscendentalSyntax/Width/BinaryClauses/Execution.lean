import TranscendentalSyntax.Width.BinaryClauses.PathReading
import TranscendentalSyntax.Width.Chains.PathClosure
import TranscendentalSyntax.Execution.Execution
import TranscendentalSyntax.Interactions.Slots

/-!
# Resource closure of actual two-literal resolvents

The theorem concerns the existing execution carrier and its certified
unifier. It allows the two resulting literals in either list order.
-/

namespace TranscendentalSyntax
namespace ResourceInteraction

open ResourcePath ResourceOverlay ResourceClosure ProtectedFork FiniteUnification

universe u v
variable {ι : Type u} {Symbol : Type v}
variable {F : ι → Flow Symbol} {δ : Interaction ι} {A : Symbol → Prop}

private theorem rename_undo (n : Nat) (t : Term Symbol) :
    (t.rename (slot n)).subst (fun z => .var ((unslot z).map Prod.snd |>.getD 0)) = t := by
  rw [Term.subst_rename]
  have he : (fun x => Term.var ((unslot (slot n x)).map Prod.snd |>.getD 0)) = (Term.var : Nat → Term Symbol) := by
    funext x
    simp
  rw [he,Term.subst_id]

theorem capped_rename {k n : Nat} {a b : Term Symbol} (h : cappedRule k a b) :
    cappedRule k (a.rename (slot n)) (b.rename (slot n)) := by
  let ρ : Nat → Term Symbol := fun x => .var (slot n x)
  let σ : Nat → Term Symbol := fun z => .var ((unslot z).map Prod.snd |>.getD 0)
  have ha : (a.subst ρ).subst σ = a := rename_undo n a
  have hb : (b.subst ρ).subst σ = b := rename_undo n b
  have hca := holes_eq_of_instances ρ σ (a := a) rfl ha
  have hcb := holes_eq_of_instances ρ σ (a := b) rfl hb
  exact ⟨linear_of_mutual ρ σ rfl ha h.1,linear_of_mutual ρ σ rfl hb h.2.1,
    h.2.2.1.subst ρ,by change holes (a.subst ρ) ≤ k; rw [← hca]; exact h.2.2.2.1,
    by change holes (b.subst ρ) ≤ k; rw [← hcb]; exact h.2.2.2.2⟩

theorem read_capped {k d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (hF : ∀ i, cappedRule k (F i).left (F i).right) :
    (readPath (leftArg F δ) (rightArg F δ) x 0 d).allRules (cappedRule k) := by
  apply read_allRules
  intro j _ hj
  have hj' := h.1.1 j (by omega)
  rw [leftArg_eq (List.getElem?_eq_getElem hj'),rightArg_eq (List.getElem?_eq_getElem hj')]
  exact capped_rename (hF δ.instances[x j])

theorem ordered_principal_cap {k d : Nat} {x : Nat → Nat} (hk : k ≤ 2)
    (h : Order δ d x) (ha : δ.Admissible (programme F) A)
    (hc : ¬ Edge δ (x d) (x 0)) (hF : ∀ i, cappedRule k (F i).left (F i).right)
    {μ : Nat → Term Symbol} (hm : Principal (δ.equations (programme F)) μ) :
    cappedRule k ((leftArg F δ (x 0)).subst μ) ((rightArg F δ (x d)).subst μ) := by
  have he := principal_path_cap hk (readPath (leftArg F δ) (rightArg F δ) x 0 d)
    (read_interaction_fresh h) (read_capped h hF) (read_principal h ha hc hm)
  simpa only [read_first,read_last,Nat.zero_add] using he

/-- A two-literal clause with either item order and capped arguments.
No assertion about an empty scalar's numerical weight is made here. -/
def CappedClause (k : Nat) (C : Clause Symbol) : Prop :=
  C = [] ∨ ∃ a b : Literal Symbol, a.sign = .neg ∧ b.sign = .pos ∧
    cappedRule k a.arg b.arg ∧
      C.Perm [.literal a,.literal b]

private theorem perm_two_of_mem {α : Type _} {l : List α} {a b : α}
    (hnd : l.Nodup) (hne : a ≠ b) (hm : ∀ z, z ∈ l ↔ z = a ∨ z = b) :
    l.Perm [a,b] := by
  have hsub : l ⊆ [a,b] := fun z hz => by
    rcases (hm z).mp hz with rfl | rfl <;> simp
  have hlen := hnd.length_le_of_subset hsub
  have ha := (hm a).mpr (Or.inl rfl)
  have hb := (hm b).mpr (Or.inr rfl)
  cases l with
  | nil => simp at ha
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at ha hb
      exact False.elim (hne (ha.trans hb.symm))
    | cons y ys =>
      cases ys with
      | nil =>
        have hx := (hm x).mp (by simp)
        have hy := (hm y).mp (by simp)
        have hxy : x ≠ y := by
          intro he
          exact (List.nodup_cons.mp hnd).1 (by simp [he])
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact False.elim (hxy rfl)
        · exact List.Perm.refl _
        · exact List.Perm.swap _ _ []
        · exact False.elim (hxy rfl)
      | cons z zs => simp at hlen

theorem open_resolventWith_perm {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) (hc : ¬ Edge δ (x d) (x 0))
    (μ : Nat → Term Symbol) :
    ∃ a b : Literal Symbol, a.sign = .neg ∧ b.sign = .pos ∧
      a.arg = (leftArg F δ (x 0)).subst μ ∧
      b.arg = (rightArg F δ (x d)).subst μ ∧
      (δ.resolventWith (programme F) μ).Perm [.literal a,.literal b] := by
  have h₀ := h.1.1 0 (Nat.zero_le _)
  have hd := h.1.1 d (Nat.le_refl _)
  let i := δ.instances[x 0]
  let j := δ.instances[x d]
  let a : Literal Symbol := ⟨.neg,(F i).input,(leftArg F δ (x 0)).subst μ⟩
  let b : Literal Symbol := ⟨.pos,(F j).output,(rightArg F δ (x d)).subst μ⟩
  refine ⟨a,b,rfl,rfl,rfl,rfl,?_⟩
  have hp : (δ.unlinked (programme F)).Perm [neg (x 0),pos (x d)] :=
    perm_two_of_mem Interaction.unlinked_nodup (fun he => by
      have hp := congrArg Occurrence.pos he
      simp [neg,pos] at hp) (path_unlinked h ha hc)
  unfold Interaction.resolventWith
  have hmap := hp.filterMap (fun o => (δ.item (programme F) o).map fun y => (y.rename (slot o.inst)).subst μ)
  have hneg := neg_item (F := F) (List.getElem?_eq_getElem h₀)
  have hpos := pos_item (F := F) (List.getElem?_eq_getElem hd)
  simp only [List.filterMap_cons,List.filterMap_nil,hneg,hpos,Option.map_some,
    Item.rename,Item.subst,Literal.subst] at hmap
  dsimp [a,b,i,j]
  rw [leftArg_eq (List.getElem?_eq_getElem h₀),rightArg_eq (List.getElem?_eq_getElem hd)]
  exact hmap

theorem open_resolventWith_ports {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) (hc : ¬ Edge δ (x d) (x 0))
    (μ : Nat → Term Symbol) :
    (δ.resolventWith (programme F) μ).Perm
      [.literal ⟨.neg,(F (δ.instances[x 0]'(h.1.1 0 (Nat.zero_le _)))).input,
        (leftArg F δ (x 0)).subst μ⟩,
       .literal ⟨.pos,(F (δ.instances[x d]'(h.1.1 d (Nat.le_refl _)))).output,
        (rightArg F δ (x d)).subst μ⟩] := by
  have h₀ := h.1.1 0 (Nat.zero_le _)
  have hd := h.1.1 d (Nat.le_refl _)
  let i := δ.instances[x 0]
  let j := δ.instances[x d]
  let a : Literal Symbol := ⟨.neg,(F i).input,(leftArg F δ (x 0)).subst μ⟩
  let b : Literal Symbol := ⟨.pos,(F j).output,(rightArg F δ (x d)).subst μ⟩
  change (δ.resolventWith (programme F) μ).Perm [.literal a,.literal b]
  have hp : (δ.unlinked (programme F)).Perm [neg (x 0),pos (x d)] :=
    perm_two_of_mem Interaction.unlinked_nodup (fun he => by
      have hp := congrArg Occurrence.pos he
      simp [neg,pos] at hp) (path_unlinked h ha hc)
  unfold Interaction.resolventWith
  have hmap := hp.filterMap (fun o => (δ.item (programme F) o).map fun y => (y.rename (slot o.inst)).subst μ)
  have hneg := neg_item (F := F) (List.getElem?_eq_getElem h₀)
  have hpos := pos_item (F := F) (List.getElem?_eq_getElem hd)
  simp only [List.filterMap_cons,List.filterMap_nil,hneg,hpos,Option.map_some,
    Item.rename,Item.subst,Literal.subst] at hmap
  dsimp [a,b,i,j]
  rw [leftArg_eq (List.getElem?_eq_getElem h₀),rightArg_eq (List.getElem?_eq_getElem hd)]
  exact hmap

theorem accepted_capped [DecidableEq Symbol] {k : Nat} (hk : k ≤ 2)
    (hF : ∀ i, cappedRule k (F i).left (F i).right)
    (h : δ.Accepted (programme F) A .closed) :
    CappedClause k (δ.resolvent (programme F)) := by
  obtain ⟨d,x,ho⟩ := order_exists h.admissible
  obtain ⟨μ,hμ⟩ := Interaction.solvable_iff_unifier.mp h.solvable
  rw [Interaction.resolvent,hμ,Option.getD_some]
  by_cases hc : Edge δ (x d) (x 0)
  · exact Or.inl (cycle_resolventWith ho h.admissible hc μ)
  · obtain ⟨a,b,ha,hb,harg,hbr,hp⟩ := open_resolventWith_perm ho h.admissible hc μ
    refine Or.inr ⟨a,b,ha,hb,?_,hp⟩
    rw [harg,hbr]
    exact ordered_principal_cap hk ho h.admissible hc hF (Interaction.unifier_principal hμ)

theorem execution_capped [DecidableEq Symbol] {k : Nat} (hk : k ≤ 2)
    (hF : ∀ i, cappedRule k (F i).left (F i).right)
    (κ : Execution (programme F) A .closed) :
    CappedClause k (Execution.resolvent (programme F) A .closed κ) :=
  accepted_capped hk hF (Execution.rep_accepted (programme F) A .closed κ)

end ResourceInteraction
end TranscendentalSyntax
